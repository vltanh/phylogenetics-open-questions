"""Use the same signature and audit generator as the Lean distribution."""
from pathlib import Path
from runpy import run_path

run_path(str(Path(__file__).resolve().parents[1]/'lean/scripts/sync.py'), run_name='__main__')
