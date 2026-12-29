"""Run the exact regression suite from the package root or the checks directory."""
from pathlib import Path
import runpy
import sys


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions are enabled.")
    code = Path(__file__).resolve().parents[1] / "code"
    sys.path.insert(0, str(code))
    runpy.run_path(str(code / "check.py"), run_name="__main__")
