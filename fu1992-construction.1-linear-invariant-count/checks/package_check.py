#!/usr/bin/env python3
"""Check the submission sources and optionally create the ZIP. Never invokes Lean/Lake."""
from pathlib import Path
from hashlib import sha256
import csv
import json
import re
import subprocess
import sys
import zipfile
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parent.parent
PALOMAR = ROOT/'lean/palomar/TransversionCount'
MANIFEST = ROOT/'submission/manifest.json'
ARCHIVE = ROOT/'submission/package.zip'
EXCLUDED = {'submission/manifest.json', 'submission/package.zip'}
BUILD_SUFFIXES = {'.aux','.log','.fls','.fdb_latexmk','.out','.synctex.gz'}


def lean_code(text):
    text = re.sub(r'/-[\s\S]*?-/', '', text)
    return re.sub(r'--[^\n]*','',text)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def payload():
    out = []
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        if rel in EXCLUDED or any(x in p.parts for x in ['.lake','__pycache__']):
            continue
        if p.suffix in BUILD_SUFFIXES:
            raise AssertionError('Remove transient build file: '+rel)
        out.append((rel,p))
    return out


def verify_archive():
    manifest = json.loads(MANIFEST.read_text())
    with zipfile.ZipFile(ARCHIVE) as z:
        expected = {ROOT.name+'/'+r for r in manifest['files']}
        expected.add(ROOT.name+'/submission/manifest.json')
        assert set(z.namelist()) == expected
        for rel, item in manifest['files'].items():
            assert digest(ROOT/rel) == item['sha256'], rel
            assert sha256(z.read(ROOT.name+'/'+rel)).hexdigest() == item['sha256'], rel
        assert z.read(ROOT.name+'/submission/manifest.json') == MANIFEST.read_bytes()


def main():
    assert sys.argv[1:] in ([], ['--bundle'])
    subprocess.run([sys.executable, str(ROOT/'lean/scripts/sync_challenge_defs.py'), '--check'], check=True)
    config = json.loads((PALOMAR/'comparator.json').read_text())
    metadata = yaml.safe_load((PALOMAR/'formalization.yaml').read_text())
    schema = json.loads((ROOT/'submission/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata,schema)
    challenge = (PALOMAR/'Challenge.lean').read_text()
    assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
    assert len(re.findall(r'\bsorry\b',lean_code(challenge)))==len(config['theorem_names'])==37
    proof_paths = list((ROOT/'lean/TransversionCount').glob('*.lean'))+[(PALOMAR/'Solution.lean')]
    for p in proof_paths:
        assert not re.search(r'\b(sorry|admit|axiom)\b',lean_code(p.read_text())),str(p)
    for p in ROOT.rglob('*.lean'):
        assert not re.search(r'^\s*(unsafe\s+)?axiom\b',lean_code(p.read_text()),re.M),str(p)
    assert b'\r\n' not in (ROOT/'docs/claim-map.tsv').read_bytes()
    with (ROOT/'docs/claim-map.tsv').open() as fh:
        claims=list(csv.DictReader(fh,delimiter='\t'))
    mapped={n for row in claims for n in row['palomar_declarations'].split(';')}
    assert mapped==set(config['theorem_names'])
    assert len(metadata['status']['main_results'])==37
    for item in metadata['status']['main_results']:
        source=(ROOT/'lean'/item['file']).read_text()
        short=item['declaration'].split('.')[-1]
        assert re.search(r'^theorem '+re.escape(short)+r'\b',source,re.M),item
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    assert metadata['status']['lean_compiled'] is False
    assert metadata['status']['axiom_audit'].startswith('not-run')
    assert metadata['review']['status']=='agent-reviewed-source-uncompiled'
    report={
        'palomar_targets':37,'intentional_challenge_placeholders':37,
        'proof_development_placeholders':0,'added_source_axioms':0,
        'all_numbered_paper_results_mapped':True,'metadata_v0_4_schema':'valid',
        'challenge_definitions_and_theorem_headers':'synchronized',
        'lean_compiled':False,'kernel_verification':'not-run','transitive_axiom_audit':'not-run',
        'comparator':'not-run','nanoda':'not-run',
        'pdf_pages_rendered_and_reviewed':9,
    }
    (ROOT/'checks/package-results.json').write_text(json.dumps(report,indent=2)+'\n')
    if sys.argv[1:]==['--bundle']:
        files=payload()
        manifest={
            'question':'fu1992-construction.1','bundle_format':1,
            'verification_status':'source-reviewed-uncompiled',
            'archive':'package.zip','hash_algorithm':'sha256',
            'files':{r:{'sha256':digest(p),'bytes':p.stat().st_size} for r,p in files},
        }
        MANIFEST.write_text(json.dumps(manifest,indent=2)+'\n')
        with zipfile.ZipFile(ARCHIVE,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
            for rel,path in files+[('submission/manifest.json',MANIFEST)]:
                info=zipfile.ZipInfo(ROOT.name+'/'+rel,(2026,11,29,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED
                info.external_attr=0o644<<16
                z.writestr(info,path.read_bytes())
    if ARCHIVE.exists():
        verify_archive()
        report['archive_hashes']='all payload files match manifest and ZIP'
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
