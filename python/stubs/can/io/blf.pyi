# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Type stubs for python-can's BLF module: the error its reader raises, and the layout it reads."""

from struct import Struct
from typing import Final

class BLFParseError(Exception):
    """A BLF file whose header the reader refuses."""

# The file header: its second field is the header size, where the first object starts.
FILE_HEADER_STRUCT: Final[Struct]

# An object's base header: signature, header size, header version, object size, object type.
OBJ_HEADER_BASE_STRUCT: Final[Struct]

# The object type of a container, the only object the reader reads messages from.
LOG_CONTAINER: Final = 10
