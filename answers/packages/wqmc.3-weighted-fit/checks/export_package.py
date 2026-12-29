#!/usr/bin/env python3
"""Export a reviewed package as text Git-tree entries and separate binary paths."""
from pathlib import Path
import argparse, importlib.util, json, os, subprocess, tempfile

parser = argparse.ArgumentParser()
parser.add_argument('root', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
root = args.root.resolve()
spec = importlib.util.spec_from_file_location('package', root/'checks/package_submission.py')
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
files = mod.payload(root)
texts, binaries = [], []
entries = []
for p in files:
    rel = p.relative_to(root).as_posix()
    sha = subprocess.check_output(['git', 'hash-object', '-w', str(p)], cwd=root.parent, text=True).strip()
    entries.append(f'100644 {sha}\t{rel}\n')
    data = p.read_bytes()
    if p.suffix == '.pdf':
        binaries.append({'path':rel, 'local_path':str(p), 'sha':sha, 'bytes':len(data)})
    else:
        texts.append({'path':rel, 'mode':'100644', 'type':'blob', 'content':data.decode('utf-8')})
with tempfile.TemporaryDirectory() as temp:
    env = os.environ.copy()
    env['GIT_INDEX_FILE'] = str(Path(temp)/'index')
    subprocess.run(['git','read-tree','--empty'], cwd=root.parent, env=env, check=True)
    subprocess.run(['git','update-index','--index-info'], input=''.join(entries), text=True,
                   cwd=root.parent, env=env, check=True)
    tree = subprocess.check_output(['git','write-tree'], cwd=root.parent, env=env, text=True).strip()
payload = {'directory':root.name, 'texts':texts, 'binaries':binaries, 'expected_tree':tree}
args.output.write_text(json.dumps(payload))
print(json.dumps({'directory':root.name,'source_files':len(files),'text_files':len(texts),
                  'binary_files':len(binaries),'expected_tree':tree}))
