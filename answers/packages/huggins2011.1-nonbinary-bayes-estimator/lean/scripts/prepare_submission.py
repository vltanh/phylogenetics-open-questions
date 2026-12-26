#!/usr/bin/env python3
"""Use the repository's standard entry point for specification synchronization."""
from pathlib import Path
import runpy

runpy.run_path(str(Path(__file__).with_name("sync_challenge_defs.py")), run_name="__main__")
