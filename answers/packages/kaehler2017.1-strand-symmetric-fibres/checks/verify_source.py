#!/usr/bin/env python3
"""Check source exports, direct dependencies and proof hygiene."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
for name in ("sync_targets", "check_package", "audit_sources"):
    subprocess.run([sys.executable, "-B", str(root / f"lean/scripts/{name}.py"),
                    *(["--check"] if name == "sync_targets" else [])], check=True)
