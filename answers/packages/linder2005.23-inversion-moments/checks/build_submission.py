"""Rebuild the source distribution and its checksum lists."""

import hashlib
import subprocess
import sys
from pathlib import Path

from package import ROOT, payload_files


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() + '  ' + path.relative_to(ROOT).as_posix() + '\n'


if __name__ == '__main__':
    subprocess.run([sys.executable, '-B', Path(__file__).with_name('package.py'), '--build'], check=True)
    target = ROOT/'submission.zip'
    signature = ROOT/'submission.zip.sha256'
    signature.write_text(checksum(target), encoding='utf-8')
    files = sorted(payload_files() + [ROOT/'MANIFEST.json', signature, target])
    (ROOT/'MANIFEST.sha256').write_text(''.join(map(checksum, files)), encoding='utf-8')
