"""Start a program that has no operating system in QEMU, and give what it gives.

QEMU makes the machine, and its UEFI firmware loads the program. qemu.chyp says what the program
does there: file 1 is the first serial port and file 2 the second, the arguments are behind
`-append`, and a device for tests ends QEMU with the status. What this command reads goes to the
third serial port, and with a window the program gets the keys that are pressed there."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import BinaryIO

from .files import Problem

QEMU = 'qemu-system-x86_64'
FIRMWARE = ('/usr/share/ovmf/OVMF.fd', '/usr/share/OVMF/OVMF.fd', '/usr/share/edk2/x64/OVMF.4m.fd', '/usr/share/edk2/ovmf/OVMF.fd')
MEMORY = '2G'                         # the program has 1 GB for pairs and 256 MB for its stack
LOST = b'BdsDxe:'                     # what the firmware says when it goes on without our program
CLEAR = re.compile(rb'(?:\x1b\[(?:2J|01;01H|=3h))*')      # the firmware clears the screen on the serial ports first
END = b'\4'                           # says that nothing more comes in: a serial port has no end itself


def command(program: str, args: list[str], out: str, err: str, show: bool = False) -> list[str]:
    if not shutil.which(QEMU):
        raise Problem(f'there is no {QEMU} here; on Debian and Ubuntu it is in the packages qemu-system-x86 and ovmf')
    firmware = next((f for f in (os.environ.get('BYSSUS_FIRMWARE'), *FIRMWARE) if f and os.path.isfile(f)), None)
    if not firmware:
        raise Problem('there is no UEFI firmware for QEMU here (package ovmf); BYSSUS_FIRMWARE can say where the file is')
    return [QEMU, '-machine', 'q35', '-m', MEMORY, '-bios', firmware, *([] if show else ['-display', 'none']), '-monitor', 'none', '-net', 'none',
            '-no-reboot', '-serial', 'file:' + out, '-serial', 'file:' + err,
            '-chardev', 'stdio,id=input,signal=off', '-serial', 'chardev:input',
            '-device', 'isa-debug-exit,iobase=0xf4,iosize=1', '-kernel', program, '-append', ' '.join(args)]


class Port:
    """What comes through a serial port, passed on while it comes."""

    def __init__(self, path: str, to: BinaryIO) -> None:
        self.path, self.to, self.seen, self.started = path, to, b'', False

    def follow(self) -> None:
        if not os.path.exists(self.path):
            return
        with open(self.path, 'rb') as f:
            f.seek(len(self.seen))
            new = f.read()
        self.seen += new
        if not self.started:
            clear = CLEAR.match(self.seen)
            assert clear
            new = self.seen[clear.end():]
            # part of a code of the firmware, or of what it says when it goes on without the program: wait for the rest
            if any(p.startswith(new) for p in (b'\x1b[2J', b'\x1b[01;01H', b'\x1b[=3h', LOST)):
                return
            if new.startswith(LOST):
                raise Problem('the firmware did not start the program')
            self.started = True
        self.to.write(new)
        self.to.flush()

    def rest(self) -> None:
        """At the end nothing is waited for."""
        self.follow()
        if not self.started:
            clear = CLEAR.match(self.seen)
            assert clear
            self.to.write(self.seen[clear.end():])
            self.to.flush()


def pass_on(to: BinaryIO) -> None:
    """What this command reads goes to the program, and then the end."""
    try:
        while data := os.read(0, 1 << 12):
            to.write(data)
            to.flush()
    except OSError:
        pass                          # there is nothing to read from, or the machine has stopped
    try:
        to.write(END)
        to.flush()
    except (OSError, ValueError):
        pass


def boot(program: str, args: list[str], show: bool = False) -> int:
    """Run it, and give its status."""
    if not os.path.isfile(program):
        raise Problem(f'no such file: {program}')
    if any(not a or ' ' in a for a in args):
        raise Problem('an argument can not be empty or have a space in it here')
    with tempfile.TemporaryDirectory() as tmp:
        out, err = Port(os.path.join(tmp, 'out'), sys.stdout.buffer), Port(os.path.join(tmp, 'err'), sys.stderr.buffer)
        qemu = subprocess.Popen(command(program, args, out.path, err.path, show),
                                stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, bufsize=0)
        assert qemu.stdin
        try:
            if not show:                      # with a window, the keys come from there
                threading.Thread(target=pass_on, args=(qemu.stdin,), daemon=True).start()
            while qemu.poll() is None:
                out.follow()
                err.follow()
                time.sleep(0.02)
        finally:
            qemu.kill()
            qemu.wait()
            assert qemu.stderr
            said = qemu.stderr.read()
        code = qemu.returncode
        # QEMU gives 2 * status + 1. When it fails itself it gives 1 too, but then the firmware did not write anything
        if code % 2 == 0 or code < 0 or not os.path.exists(out.path) or not os.path.getsize(out.path):
            raise Problem(f'the machine stopped without a status from the program ({code})\n{said.decode(errors="replace")}')
        out.rest()
        err.rest()
        return code // 2
