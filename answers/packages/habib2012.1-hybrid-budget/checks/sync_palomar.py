"""Render or check Challenge, Solution, Comparator inputs and metadata."""

from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    lean = Path(__file__).resolve().parents[1] / "lean"
    for helper in ("sync_targets", "update_metadata"):
        subprocess.run([sys.executable, "-B", f"scripts/{helper}.py", *sys.argv[1:]],
                       cwd=lean, check=True)
