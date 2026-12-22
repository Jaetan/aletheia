# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""An extra a user installs admits no release of its library that harms the host.

A fresh install takes the newest release a range admits, so no install of ours
shows a floor that is too low: a user's venv keeps the release it already has
wherever the range admits it.
"""

from __future__ import annotations

from _manifest_extras import asked_by
from packaging.specifiers import SpecifierSet

from tools._manifests import DistributionName, ExtraName

# The last PyYAML that doubles the pairs of a mapping at each nested merge key.
_DOUBLES_MERGED_PAIRS = "6.0.3"


def test_the_yaml_extra_refuses_a_pyyaml_that_doubles_merged_pairs() -> None:
    """The YAML check loader is never installed beside a PyYAML a short file exhausts."""
    admits = {
        name: SpecifierSet(spec).contains(_DOUBLES_MERGED_PAIRS)
        for name, spec in asked_by(ExtraName("yaml")).items()
    }
    assert admits == {DistributionName("pyyaml"): False}
