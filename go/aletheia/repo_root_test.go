// SPDX-FileCopyrightText: 2025 Nicolas Pelletier
// SPDX-License-Identifier: BSD-2-Clause

package aletheia

import (
	"path/filepath"
	"runtime"
	"testing"
)

// repoRoot is the repository the package's tests read their fixtures and
// documents from: the one this source file sits two directories below.
func repoRoot(tb testing.TB) string {
	tb.Helper()
	_, here, _, ok := runtime.Caller(0)
	if !ok {
		tb.Fatal("runtime.Caller(0) failed")
	}
	return filepath.Join(filepath.Dir(here), "..", "..")
}

// RepoRoot is repoRoot for the external test package.
var RepoRoot = repoRoot
