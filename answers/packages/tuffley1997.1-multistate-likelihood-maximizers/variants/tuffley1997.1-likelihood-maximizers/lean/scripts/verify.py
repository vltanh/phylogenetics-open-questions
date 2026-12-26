#!/usr/bin/env python3
"""Compile every project module sequentially, then audit and synchronize.

Run `lake exe cache get` first to install the pinned dependency artifacts.
This uses the same Lean flags as the recorded verification and avoids running
several compiler processes at once on machines with limited memory.
"""
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    'LikelihoodFaces/Defs.lean',
    'LikelihoodFaces/Components.lean',
    'LikelihoodFaces/Weights.lean',
    'LikelihoodFaces/Average.lean',
    'LikelihoodFaces/Main.lean',
    'LikelihoodFaces/Classification.lean',
    'palomar/LikelihoodFaces/Challenge.lean',
    'palomar/LikelihoodFaces/Solution.lean',
]


def main():
    packages = ROOT / '.lake/packages'
    if not packages.is_dir():
        raise SystemExit('Install dependencies first: lake exe cache get')
    output_root = ROOT / '.lake/build/lib/lean'
    paths = [output_root]
    paths += [p / '.lake/build/lib/lean' for p in packages.iterdir() if p.is_dir()]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    command = ['lean', '-j1', '-DautoImplicit=false']
    for filename in MODULES:
        source = Path(filename)
        is_palomar = source.parts[0] == 'palomar'
        relative = source.relative_to('palomar') if is_palomar else source
        output = output_root / relative.with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        root_flags = ['-R', 'palomar'] if is_palomar else []
        print(f'Checking {filename}', flush=True)
        subprocess.run(command + root_flags + ['-o', str(output), filename],
                       cwd=ROOT, env=env, check=True)
    subprocess.run(command + ['scripts/Audit.lean'], cwd=ROOT, env=env, check=True)
    subprocess.run([sys.executable, 'scripts/sync_challenge.py', '--check'],
                   cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
