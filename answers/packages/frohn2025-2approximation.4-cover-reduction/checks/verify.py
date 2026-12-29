"""Run the exact switching and tree-child augmentation checks in the archive."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
for filename in ("verify.py", "verify_repair.py"):
    subprocess.run([sys.executable, "-B", str(root / filename)], check=True)
