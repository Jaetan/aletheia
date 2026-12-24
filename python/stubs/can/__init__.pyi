# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Type stubs for python-can library.

Only covers the subset of python-can API used by Aletheia's can_log module.
python-can is a third-party library with incomplete type annotations.
"""

from collections.abc import Iterator
from io import BufferedIOBase
from os import PathLike
from types import TracebackType
from typing import Self

class Message:
    """CAN message from a log file."""

    timestamp: float
    arbitration_id: int
    data: bytearray
    dlc: int
    is_error_frame: bool
    is_remote_frame: bool
    is_extended_id: bool
    is_fd: bool
    bitrate_switch: bool
    error_state_indicator: bool
    channel: int | str | None

    def __init__(
        self,
        timestamp: float = ...,
        arbitration_id: int = ...,
        data: bytearray | bytes | None = ...,
        dlc: int | None = ...,
        is_error_frame: bool = ...,
        is_remote_frame: bool = ...,
        is_extended_id: bool = ...,
        is_fd: bool = ...,
        bitrate_switch: bool = ...,
        error_state_indicator: bool = ...,
        channel: int | str | None = ...,
    ) -> None: ...

class LogReader(Iterator[Message]):
    """Read CAN messages from a log file.

    Auto-detects format from file extension (.asc, .blf, .csv, .log, .mf4, .trc).
    """

    def __init__(self, filename: str | PathLike[str]) -> None: ...
    def __iter__(self) -> Self: ...
    def __next__(self) -> Message: ...
    def stop(self) -> None: ...

class ASCWriter:
    """Write CAN messages to an ASC file."""

    def __init__(self, filename: str | PathLike[str], channel: int = 1) -> None: ...
    def on_message_received(self, msg: Message) -> None: ...
    def stop(self) -> None: ...

class MessageWriter:
    """Write CAN messages to a log file, in the format its extension names."""

    def __enter__(self) -> Self: ...
    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc_value: BaseException | None,
        traceback: TracebackType | None,
    ) -> None: ...
    def on_message_received(self, msg: Message) -> None: ...
    def stop(self) -> None: ...

class BLFReader(Iterator[Message]):
    """Read CAN messages from a BLF file; its header is read when it is made."""

    file_size: int

    def __init__(self, file: BufferedIOBase) -> None: ...
    def __iter__(self) -> Self: ...
    def __next__(self) -> Message: ...
    def stop(self) -> None: ...

class BLFWriter(MessageWriter):
    """Write CAN messages to a BLF file, in containers of at most *max_container_size* bytes."""

    def __init__(self, file: PathLike[str], *, max_container_size: int = ...) -> None: ...

def Logger(filename: PathLike[str]) -> MessageWriter:
    """Return the writer for the format the extension of *filename* names."""
