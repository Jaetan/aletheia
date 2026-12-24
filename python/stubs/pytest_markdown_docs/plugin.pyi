# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
import pathlib
from collections.abc import Generator
from enum import Enum
from typing import Self, TypedDict, Unpack

import pytest
from markdown_it import MarkdownIt
from pytest_markdown_docs.definitions import FenceTestDefinition

class FenceSyntax(Enum):
    default = "default"
    superfences = "superfences"

class _ItemKeywords(TypedDict):
    name: str
    test_definition: FenceTestDefinition

class MarkdownInlinePythonItem(pytest.Item):
    test_definition: FenceTestDefinition
    start_line: int
    fixture_request: pytest.FixtureRequest
    @classmethod
    def from_parent(cls, parent: pytest.Collector, **kw: Unpack[_ItemKeywords]) -> Self: ...
    def __init__(
        self,
        name: str,
        parent: MarkdownDocstringCodeModule | MarkdownTextFile,
        test_definition: FenceTestDefinition,
    ) -> None: ...

class MarkdownDocstringCodeModule(pytest.Module):
    def collect(self) -> Generator[MarkdownInlinePythonItem]: ...

class MarkdownTextFile(pytest.File):
    def collect(self) -> Generator[MarkdownInlinePythonItem]: ...

def extract_fence_tests(
    markdown_it_parser: MarkdownIt,
    markdown_string: str,
    start_line_offset: int,
    source_path: pathlib.Path,
    markdown_type: str = "md",
    fence_syntax: FenceSyntax = ...,
) -> Generator[FenceTestDefinition]: ...
