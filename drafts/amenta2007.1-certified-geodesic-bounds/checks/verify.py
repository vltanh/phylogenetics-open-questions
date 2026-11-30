#!/usr/bin/env python3
"""Run independent core certificate checks and source packaging checks."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT / "checks" / "check_certificates.py")], check=True)
subprocess.run([sys.executable, str(ROOT / "lean" / "scripts" / "check_package.py")], check=True)
print("Core checks passed. Separate SOCP extension: python3 checks/dual_schedule.py --self-check")
