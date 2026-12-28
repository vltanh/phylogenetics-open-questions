#!/usr/bin/env bash
set -euo pipefail

# Run from the selected Lean project. The submitted JSON remains unchanged;
# the temporary configuration explicitly selects the bundled extra kernels.
config_source=$(python3 - <<'PY'
from pathlib import Path
paths = sorted(Path('palomar').glob('*/comparator.json'))
assert len(paths) == 1, paths
print(paths[0])
PY
)
tool_prefix=$(lean --print-prefix)
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config_source" "$config" "$tool_prefix" <<'PY'
import json
import pathlib
import sys

source, target, prefix = sys.argv[1:]
data = json.loads(pathlib.Path(source).read_text())
assert 'external_kernels' not in data
data.pop('enable_nanoda', None)
data['external_kernels'] = {
    'nanoda': [f'{prefix}/bin/nanoda_bin'],
    'con-ron': [f'{prefix}/bin/con-ron'],
}
pathlib.Path(target).write_text(json.dumps(data, indent=2) + '\n')
PY

result=0
lake comparator --config "$config" --json > comparator-report.json || result=$?
python3 - <<'PY'
import json
import re
import subprocess
import tempfile
from pathlib import Path
data = json.loads(Path('comparator-report.json').read_text())
print('Comparator verdict:', data.get('judgement'))
for name, report in data.get('report', {}).items():
    if isinstance(report, dict) and 'judgement' in report:
        print(name + ':', report['judgement'])
        if report['judgement'] != 'success':
            print(json.dumps(report, indent=2))
    elif name == 'kernel_reports':
        for kernel, result in report.items():
            print('kernel ' + kernel + ':', result.get('judgement'))
if data.get('judgement') != 'accepted':
    match = re.search(r"Const does not match between challenge and target '([A-Za-z0-9_.']+)'", json.dumps(data))
    if match:
        name = match.group(1)
        config = json.loads(next(Path('palomar').glob('*/comparator.json')).read_text())
        for kind in ('challenge_module', 'solution_module'):
            module = config[kind]
            assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", module)
            with tempfile.NamedTemporaryFile(mode='w', suffix='.lean') as stream:
                stream.write(f'module\nimport {module}\nset_option pp.all true\n#print {name}\n')
                stream.flush()
                print(f'Definition diagnostic from {module}:', flush=True)
                subprocess.run(['lake', 'env', 'lean', stream.name], check=False)

PY
exit "$result"
