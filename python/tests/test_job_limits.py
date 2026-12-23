# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Every job ends inside one limit, and a required check never passes for a job that did not run.

GitHub stops a job at its ``timeout-minutes``, six hours where it names none, so
the limit is what keeps a job that grew from holding a pull request: a job that
nears it is cut in more parts.  A cut makes jobs that wait on others, and GitHub
skips a job whose needed job failed.  The ruleset reads a skipped check as
passed, so a job reporting a required context runs whatever became of the jobs it
needs, and fails unless each of them succeeded.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

import pytest
from _workflows import (
    REQUIRED_CONTEXTS,
    JobId,
    JobName,
    needed_by,
    reported_names,
    whole_jobs,
)

if TYPE_CHECKING:
    from _workflows import Job, Step, WorkflowJob

# The longest a job may run, in minutes.
LIMIT_MINUTES = 25


def _over_the_limit(job: Job) -> bool:
    """Say whether a job names no limit, one past the limit, or one only a run can read."""
    limit = job.get("timeout-minutes", "")
    return not limit.isdecimal() or not 0 < int(limit) <= LIMIT_MINUTES


def test_every_job_that_runs_steps_ends_inside_the_limit() -> None:
    """Each names its limit as a number; a job calling a workflow takes none, its jobs their own."""
    over = {
        entry.label: entry.job.get("timeout-minutes")
        for entry in whole_jobs()
        if "steps" in entry.job and _over_the_limit(entry.job)
    }
    assert not over, f"jobs with no limit of at most {LIMIT_MINUTES} minutes: {over}"


def _required_jobs() -> list[WorkflowJob]:
    """Every job reporting a context the ruleset requires."""
    return [
        entry
        for entry in whole_jobs()
        if reported_names(entry.job_id, entry.job) & REQUIRED_CONTEXTS
    ]


def _fails_unless_succeeded(step: Step, needed: JobId) -> bool:
    """Say whether a step reads the needed job's result and fails unless it is success."""
    script = step.get("run", "")
    return any(
        value == f"${{{{ needs.{needed}.result }}}}"
        and (f'test "${{{name}}}" = success' in script or f'"${{{name}}}" != "success"' in script)
        for name, value in step.get("env", {}).items()
    )


def test_every_required_context_is_one_job_s() -> None:
    """Each required name is reported by exactly one job, so there is something to hold."""
    reported = [
        name
        for entry in _required_jobs()
        for name in reported_names(entry.job_id, entry.job) & REQUIRED_CONTEXTS
    ]
    assert sorted(reported) == sorted(REQUIRED_CONTEXTS)


@pytest.mark.parametrize("entry", _required_jobs(), ids=lambda entry: entry.label)
def test_a_required_check_runs_and_fails_unless_every_job_it_needs_succeeded(
    entry: WorkflowJob,
) -> None:
    """The job overrides the skip, and a step with no condition reads each needed job's result."""
    needed = needed_by(entry.job)
    if not needed:
        return
    condition = entry.job.get("if", "")
    assert condition in {"${{ !cancelled() }}", "${{ always() }}"}, (
        f"{entry.label} is skipped, which reads as passed, when a job it needs fails"
    )
    unread = [
        job_id
        for job_id in needed
        if not any(
            "if" not in step and _fails_unless_succeeded(step, job_id)
            for step in entry.job.get("steps", [])
        )
    ]
    assert not unread, f"{entry.label} passes whatever became of {unread}"


def test_the_required_checks_that_need_a_job_are_the_ones_held() -> None:
    """The parametrized test above passes a job needing none, so the others are named here."""
    waiting = {entry.label for entry in _required_jobs() if needed_by(entry.job)}
    assert waiting == {
        JobName("pr-full-ci.yml:all-gates"),
        JobName("pr-heavy-lanes.yml:mutation"),
        JobName("benchmark.yml:benchmark"),
    }
