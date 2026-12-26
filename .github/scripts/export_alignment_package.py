"""Export one question into an isolated, ordinary Palomar source snapshot.

Usage: python .github/scripts/export_alignment_package.py QUESTION DESTINATION
The destination must not already exist. No repository or network is modified.
"""
from pathlib import Path
import shutil
import sys

repo = Path(__file__).resolve().parents[2]
question, destination = sys.argv[1:]
allowed = {
    'ukkonen1985.1-edit-normalization',
    'kobayashi1998.2-metric-projection-bounds',
    'sate-ii.1-gtr-alignment-degeneracy',
}
assert question in allowed, question
target = Path(destination).resolve()
assert not target.exists(), f'Refusing to overwrite {target}'
source = repo / 'answers' / 'packages' / question

def ignored(_directory, names):
    temporary = {name for name in names if name.endswith(
        ('.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.synctex.gz'))}
    return temporary | (set(names) & {
        '.lake', '.git', '__pycache__', '.DS_Store',
        'axiom-audit.log', 'comparator-report.json', 'SUBMISSION.json'})

shutil.copytree(source, target, ignore=ignored, symlinks=False)
shutil.copyfile(repo / 'LICENSE', target / 'LICENSE')
scripts = target / '.github' / 'scripts'
scripts.mkdir(parents=True)
for name in ('check_alignment_package.py', 'check_alignment_axioms.py',
             'verify_alignment_comparator.sh'):
    shutil.copyfile(repo / '.github' / 'scripts' / name, scripts / name)
workflow = (repo / '.github' / 'workflows' / 'alignment-lean.yml').read_text()
start = workflow.index('on:')
end = workflow.index('\npermissions:')
workflow = workflow[:start] + 'on: [push, workflow_dispatch]\n' + workflow[end:]
start = workflow.index('    strategy:')
end = workflow.index('    steps:', start)
workflow = workflow[:start] + workflow[end:]
workflow = workflow.replace('name: Alignment formal proofs', 'name: Palomar proof package')
workflow = workflow.replace('    name: ${{ matrix.package }}', f'    name: {question}')
workflow = workflow.replace('answers/packages/${{ matrix.package }}/lean', 'lean')
workflow = workflow.replace('"answers/packages/${{ matrix.package }}"', '"."')
workflow = workflow.replace('${{ matrix.package }}', question)
workflows = target / '.github' / 'workflows'
workflows.mkdir()
(workflows / 'verify.yml').write_text(workflow)
print(f'Exported {question} to {target}')
