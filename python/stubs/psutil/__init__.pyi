# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Type stubs for the psutil library.

Only covers the subset of psutil Aletheia's stability harness uses, where the
library's own source leaves a memory reading's fields untyped.
"""

from typing import NamedTuple

PROCFS_PATH: str

class Error(Exception): ...

class _MemoryReading(NamedTuple):
    rss: int
    vms: int
    shared: int
    text: int
    lib: int
    data: int
    dirty: int

class Process:
    def __init__(self, pid: int | None = None) -> None: ...
    def memory_info(self) -> _MemoryReading: ...
