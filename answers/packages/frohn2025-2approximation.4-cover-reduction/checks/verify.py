"""Verify the raw networks and the score transformations."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))

import indicator
import parental
import selector
import twigs

if __name__ == "__main__":
    for filename in ("verify.py", "verify_repair.py", "verify_orchard.py"):
        subprocess.run([sys.executable, "-B", str(root / filename)], check=True)
    selector.run()
    indicator.run()
    parental.run()
    twigs.run()
