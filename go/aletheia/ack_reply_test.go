//go:build cgo && linux

// SPDX-FileCopyrightText: 2025 Nicolas Pelletier
// SPDX-License-Identifier: BSD-2-Clause

package aletheia

import "testing"

// The kernel answers a frame, an error event and a remote event that change no
// property with the one text the decoders compare with, byte for byte. Off that
// text an acknowledgement is still read, as JSON, so only its bytes show a
// comparison that never matches.
func TestAckReply_IsTheKernelsAnswerToEveryEvent(t *testing.T) {
	c := newFFIClient(t)
	breakRequire(t, breakLoad(t, c, breakMixedText), "status", "success")
	if _, err := c.backend.StartStreamBinary(c.state); err != nil {
		t.Fatal(err)
	}
	id, dlc := breakStandardFrame(t)
	at := func(us int64) Timestamp { return Timestamp{Microseconds: us} }

	frame, err := c.backend.SendFrameBinary(c.state, at(1000), id, dlc, breakMixedFrame, nil, nil)
	if frame != ackReply || err != nil {
		t.Errorf("a frame is answered %q, %v, want %q", frame, err, ackReply)
	}
	event, err := c.backend.SendErrorBinary(c.state, at(2000))
	if event != ackReply || err != nil {
		t.Errorf("an error event is answered %q, %v, want %q", event, err, ackReply)
	}
	remote, err := c.backend.SendRemoteBinary(c.state, at(3000), id)
	if remote != ackReply || err != nil {
		t.Errorf("a remote event is answered %q, %v, want %q", remote, err, ackReply)
	}
}
