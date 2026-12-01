#!/usr/bin/env python3
"""Compare the compiled Challenge and Solution with the sandbox retained.

Run scripts/verify.py first. This helper exports the selected declarations
from the existing .olean files using the pinned toolchain's leanexport, then
uses Lake Comparator's documented --challenge-from-export and
--solution-from-export options. Exports live in a temporary directory and are
removed after comparison. The JSON report records the actual kernel results.

This verifies the exported statements and proof dependencies; it does not
claim a fresh source build inside Comparator's sandbox. The source-to-module
build and definition synchronization are separate steps in scripts/verify.py.

The primitive list below mirrors builtinTargets, primitiveTargets, and
compareIt in the bundled Lean v4.37.0-rc1 Lake/CLI/Check.lean. LeanExport.lean
specifies the command syntax: leanexport MODULE -- DECLARATION ... .
"""
import argparse
import json
import os
from pathlib import Path
import resource
import shlex
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
PRIMITIVES = [
    'Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div',
    'Nat.mod', 'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor',
    'Nat.shiftLeft', 'Nat.shiftRight', 'String.ofList', 'Char.ofNat',
    'List', 'eagerReduce', 'Nat', 'String', 'String.mk', 'Char',
    'optParam', 'autoParam', 'semiOutParam', 'outParam',
]
QUOTIENTS = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', type=Path, help='Comparator JSON, relative to the Lean project')
    parser.add_argument('--report', type=Path,
                        default=Path('.lake/comparator-report.json'),
                        help='Result JSON, relative to the Lean project')
    parser.add_argument('--per-theorem', action='store_true',
                        help='Compare each configured theorem in a separate batch to reduce memory')
    args = parser.parse_args()
    if (ROOT / 'lean-toolchain').read_text().strip() != TOOLCHAIN:
        raise SystemExit('Review the primitive export list for the changed Lean toolchain.')
    if args.config is None:
        configs = sorted((ROOT / 'palomar').glob('*/comparator.json'))
        if len(configs) != 1:
            raise SystemExit('Supply --config: exactly one Palomar configuration was expected.')
        config_path = configs[0]
    else:
        config_path = (ROOT / args.config).resolve()
    config = json.loads(config_path.read_text())
    permitted = config['permitted_axioms']
    builtins = QUOTIENTS if 'Quot.sound' in permitted else []

    # `lean` is resolved by elan in this project's pinned toolchain directory.
    prefix = Path(subprocess.check_output(
        ['lean', '--print-prefix'], cwd=ROOT, text=True).strip())
    binary_dir = prefix / 'bin'
    package_dir = ROOT / '.lake/packages'
    if not package_dir.is_dir():
        raise SystemExit('Install dependencies and compile the project first.')
    paths = [ROOT / '.lake/build/lib/lean']
    paths += [p / '.lake/build/lib/lean'
              for p in sorted(package_dir.iterdir()) if p.is_dir()]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    env['PATH'] = str(binary_dir) + os.pathsep + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_ABORT_ON_PANIC'] = '1'

    batches = ([[name] for name in config['theorem_names']]
               if args.per_theorem and config['theorem_names']
               else [config['theorem_names']])
    summary = {'verification_mode': 'per-theorem-export' if args.per_theorem else 'export',
               'theorem_names': config['theorem_names'], 'reports': []}
    for names in batches:
        targets = list(dict.fromkeys(builtins + names + permitted + PRIMITIVES
                                    + (config.get('definition_names') or [])))
        record = {'theorem_names': names, 'exports': {}}
        summary['reports'].append(record)
        with tempfile.TemporaryDirectory(prefix='palomar-comparator-') as directory:
            directory = Path(directory)
            exports = {}
            for side in ('challenge', 'solution'):
                module = config[f'{side}_module']
                artifact = ROOT / '.lake/build/lib/lean' / Path(*module.split('.'))
                if not artifact.with_suffix('.olean').is_file():
                    raise SystemExit(f'Compile {module} before exporting it.')
                exports[side] = directory / f'{side}.ndjson'
                command = [str(binary_dir / 'leanexport'), module, '--'] + targets
                print(shlex.join(command), file=sys.stderr, flush=True)
                with exports[side].open('wb') as output:
                    result = subprocess.run(command, cwd=ROOT, env=env, stdout=output)
                metric = {'exit_code': result.returncode,
                          'bytes': exports[side].stat().st_size,
                          'cumulative_child_peak_rss_kib':
                              resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
                record['exports'][side] = metric
                print(f'{side} export: {json.dumps(metric)}', file=sys.stderr, flush=True)
                if result.returncode:
                    record['export_failure'] = side
                    break
            if 'export_failure' in record:
                break

            batch_config = dict(config, theorem_names=names)
            batch_config_path = directory / 'comparator.json'
            batch_config_path.write_text(json.dumps(batch_config))
            command = [str(binary_dir / 'lake'), 'comparator',
                       f'--config={batch_config_path}',
                       f'--challenge-from-export={exports["challenge"]}',
                       f'--solution-from-export={exports["solution"]}', '--json']
            print(shlex.join(command), file=sys.stderr, flush=True)
            result = subprocess.run(command, cwd=ROOT, env=env,
                                    stdout=subprocess.PIPE, text=True)
            record['exit_code'] = result.returncode
            try:
                record['comparator'] = json.loads(result.stdout)
            except json.JSONDecodeError:
                record['unparsed_output'] = result.stdout
            print(result.stdout, file=sys.stderr, flush=True)
    complete = len(summary['reports']) == len(batches)
    accepted = complete and all(record.get('comparator', {}).get('judgement') == 'accepted'
                                for record in summary['reports'])
    summary['judgement'] = 'accepted' if accepted else 'not-accepted'
    summary['all_batches_attempted'] = complete
    report = ROOT / args.report
    report.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(summary, indent=2) + '\n'
    report.write_text(rendered)
    sys.stdout.write(rendered)
    print(f'Comparator report: {report}', file=sys.stderr)
    return 0 if accepted else 1


if __name__ == '__main__':
    raise SystemExit(main())
