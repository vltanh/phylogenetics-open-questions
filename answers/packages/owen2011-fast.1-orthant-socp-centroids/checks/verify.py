#!/usr/bin/env python3
"""Run numerical/exact prototype checks and source-only package checks.

This does not compile Lean, run the comparator, or certify a numerical gap.
Install requirements.txt before running it.
"""
from pathlib import Path
import runpy

from check_mean_socp import main


if __name__ == "__main__":
    main()
    runpy.run_path(str(Path(__file__).resolve().parents[1] /
                       "lean/scripts/check_package.py"), run_name="__main__")
