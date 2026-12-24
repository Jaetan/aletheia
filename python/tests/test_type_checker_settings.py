# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The type checker runs with the rules the Python standards ask for.

A rule turned off is silent: the check still passes, and what the rule refused
goes through unseen. So every rule setting of ``[tool.basedpyright]`` in
``python/pyproject.toml`` is compared whole, the execution environments'
settings included.

``reportAny`` refuses a value of type Any where it is bound, passed or read. It
reports none in a condition, in an ``assert`` or in the argument of a ``cast``,
so there a value without a type still goes through.
"""

from __future__ import annotations

import tomllib

from _repo_root import REPO_ROOT

from tools._common import TomlString, TomlTable, TomlValue

# Each rule setting of the type checker's table, and the mode the rules start from.
_SETTINGS: dict[TomlString, TomlValue] = {
    TomlString("typeCheckingMode"): TomlString("strict"),
    TomlString("reportUnknownMemberType"): TomlString("error"),
    TomlString("reportUnknownArgumentType"): TomlString("error"),
    TomlString("reportUnknownVariableType"): TomlString("error"),
    TomlString("reportExplicitAny"): TomlString("error"),
    TomlString("reportAny"): TomlString("error"),
    TomlString("reportPrivateUsage"): TomlString("error"),
    TomlString("reportMissingModuleSource"): False,
    TomlString("reportImplicitStringConcatenation"): TomlString("error"),
}


def _rule_settings(table: TomlTable) -> dict[TomlString, TomlValue]:
    """Return the entries of ``table`` that set a rule or the mode the rules start from."""
    return {
        key: value
        for key, value in table.items()
        if key == "typeCheckingMode" or key.startswith("report")
    }


def _checker_table() -> TomlTable:
    """Return ``[tool.basedpyright]`` of ``python/pyproject.toml``."""
    text = (REPO_ROOT / "python" / "pyproject.toml").read_text(encoding="utf-8")
    tool = tomllib.loads(text)[TomlString("tool")]
    assert isinstance(tool, dict)
    table = tool[TomlString("basedpyright")]
    assert isinstance(table, dict)
    return table


def test_every_rule_of_the_type_checker_is_set_as_the_standards_ask() -> None:
    """The table's rule settings are the expected ones, whole: none is missing, added or changed."""
    assert _rule_settings(_checker_table()) == _SETTINGS


def test_no_execution_environment_sets_a_rule_of_its_own() -> None:
    """An execution environment inherits the table's rules: none relaxes one for its part."""
    environments = _checker_table()[TomlString("executionEnvironments")]
    assert isinstance(environments, list)
    tables = [environment for environment in environments if isinstance(environment, dict)]
    assert [_rule_settings(environment) for environment in tables] == [{} for _ in environments]
