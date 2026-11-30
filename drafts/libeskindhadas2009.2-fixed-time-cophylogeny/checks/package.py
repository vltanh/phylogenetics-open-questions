#!/usr/bin/env python3
"""Regenerate independent statements, source checks, manifest and submission.zip."""
from pathlib import Path
import re,json,hashlib,zipfile,sys
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'lean/FixedTimeCophylogeny'
PAL=ROOT/'lean/palomar/FixedTimeCophylogeny'
FILES=['Defs.lean','Host.lean','Main.lean','Graph.lean','Semantics.lean']
TARGETS={
 'reachability_is_closure':('Host.lean','u v'),
 'host_binary':('Host.lean',''),
 'host_reticulation_count':('Host.lean',''),
 'fork_table':('Host.lean','k a b'),
 'association_map_bijection':('Main.lean','I hm'),
 'parasite_node_count':('Main.lean','n m hm'),
 'admissible_time_bound':('Main.lean','n m hm'),
 'parasite_arcs_increase':('Graph.lean','I hm h'),
 'root_reaches_every_node':('Graph.lean','I hm v'),
 'feasible_all_arcs_stay':('Graph.lean','hA h'),
 'parents_spec':('Graph.lean','I hm x y'),
 'children_spec':('Graph.lean','I hm x y'),
 'parents_nodup':('Graph.lean','I hm v'),
 'children_nodup':('Graph.lean','I hm v'),
 'parasite_binary_degrees':('Graph.lean','I hm v'),
 'parasite_reticulation_count':('Graph.lean','I hm'),
 'event_semantics_specialization':('Semantics.lean','I hm A'),
 'source_feasibility_iff_coloring':('Semantics.lean','I hm'),
 'source_association_map_bijection':('Semantics.lean','I hm'),
}

def blocks(text):
    starts=list(re.finditer(r'^(?:abbrev|def|inductive|structure|theorem)\s+([\w]+)',text,re.M))
    for i,m in enumerate(starts):
        b=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        b=re.split(r'^end FixedTimeCophylogeny',b,flags=re.M)[0]
        # Strip inter-declaration documentation belonging to the following declaration.
        b=re.sub(r'\n/--[\s\S]*?-/\s*$','',b)
        yield m.group(1),b.strip()

def run():
    texts={f:(LIB/f).read_text() for f in FILES}
    definitions=[]
    for f in FILES:
        for name,b in blocks(texts[f]):
            if b.startswith(('def ','abbrev ','inductive ','structure ')) and name!='reconstructionEquiv':
                definitions.append(b)
    defs='\n\n'.join(definitions)+'\n'
    headers={}
    for name,(f,args) in TARGETS.items():
        b=dict(blocks(texts[f]))[name]
        headers[name]=b[:b.index(' := by')]
    challenge='import Mathlib\n\nnamespace FixedTimeCophylogeny\n\n'+defs+'\nend FixedTimeCophylogeny\n\nnamespace FixedTimeCophylogenyChallenge\nopen FixedTimeCophylogeny\n\n'
    solution='import FixedTimeCophylogeny.Semantics\n\nnamespace FixedTimeCophylogenyChallenge\nopen FixedTimeCophylogeny\n\n'
    for name,(_,args) in TARGETS.items():
        challenge+=headers[name]+' := by\n  sorry\n\n'
        solution+=headers[name]+' := by\n  exact FixedTimeCophylogeny.'+name+(' '+args if args else '')+'\n\n'
    challenge+='end FixedTimeCophylogenyChallenge\n';solution+='end FixedTimeCophylogenyChallenge\n'
    (PAL/'Challenge.lean').write_text(challenge);(PAL/'Solution.lean').write_text(solution)
    comparator={'challenge_module':'FixedTimeCophylogeny.Challenge','solution_module':'FixedTimeCophylogeny.Solution',
       'theorem_names':['FixedTimeCophylogenyChallenge.'+n for n in TARGETS],
       'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    (PAL/'comparator.json').write_text(json.dumps(comparator,indent=2)+'\n')
    audit='import FixedTimeCophylogeny.Semantics\n\n'+'\n'.join('#print axioms FixedTimeCophylogeny.'+n for n in TARGETS)+'\n'
    (ROOT/'lean/scripts/Audit.lean').write_text(audit)
    for f,t in texts.items():
        # Count only actual tokens in proof-bearing code, not prose labels.
        stripped=re.sub(r'/-[\s\S]*?-/','',t)
        stripped=re.sub(r'--[^\n]*','',stripped)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',stripped),f
    for name in TARGETS:
        assert headers[name] in challenge and headers[name] in solution
    report={'targets':len(TARGETS),'canonical_definition_copies':len(definitions),
       'statement_headers_match':True,'library_admissions':0,
       'lean_compilation':'not run','kernel_check':'not run','comparator_execution':'not run'}
    (ROOT/'checks/static-report.json').write_text(json.dumps(report,indent=2)+'\n')
    excluded={'.aux','.log','.out','.toc','.png','.zip','.pyc'}
    paths=[p for p in ROOT.rglob('*') if p.is_file() and p.suffix not in excluded and p.name!='MANIFEST.sha256' and '.lake' not in p.parts and '__pycache__' not in p.parts]
    paths.sort()
    manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(ROOT))+'\n' for p in paths)
    (ROOT/'MANIFEST.sha256').write_text(manifest)
    paths.append(ROOT/'MANIFEST.sha256')
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(paths):
            info=zipfile.ZipInfo(str(p.relative_to(ROOT)),(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED; info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    with zipfile.ZipFile(ROOT/'submission.zip') as z:
        for p in paths: assert z.read(str(p.relative_to(ROOT)))==p.read_bytes()
    print(json.dumps(report,indent=2))

if __name__=='__main__':run()
