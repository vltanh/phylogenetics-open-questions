#!/usr/bin/env python3
"""Regenerate exact copied definitions and theorem signatures, or check them."""
from pathlib import Path
import subprocess,sys
R=Path(__file__).resolve().parents[1]
files=[R/'palomar/MetricProjection'/f for f in ['Challenge.lean','Solution.lean','comparator.json']]
before={p:p.read_bytes() for p in files}
subprocess.run([sys.executable,str(R/'scripts/package.py')],check=True)
if '--check' in sys.argv:
    changed=[p.name for p in files if p.read_bytes()!=before[p]]
    if changed:
        for p,b in before.items():p.write_bytes(b)
        raise SystemExit('Out of sync: '+', '.join(changed))
    print('Copied definitions and signatures are synchronized with the library sources.')
