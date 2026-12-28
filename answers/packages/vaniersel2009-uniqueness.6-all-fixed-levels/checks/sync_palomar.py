"""Generate or check the standalone challenge, solution and comparison targets."""

from pathlib import Path
import runpy


if __name__ == '__main__':
    script = Path(__file__).resolve().parents[1] / 'lean/scripts/sync_targets.py'
    runpy.run_path(str(script), run_name='__main__')
