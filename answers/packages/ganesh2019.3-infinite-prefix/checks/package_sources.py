#!/usr/bin/env python3
"""Build independent Challenge definitions and exactly matching Solution statements."""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'
SRC=LEAN/'InfinitePrefix'
DEST=LEAN/'palomar'/'InfinitePrefix'
DEST.mkdir(parents=True,exist_ok=True)
FILES=['Law','Words','Clades','Quartets','Consistency','Constants']
boundary=re.compile(r'(?m)^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma|def|abbrev|inductive|namespace|end|variable|open|noncomputable|attribute)\b|^/--')

def command(file,name,kind='theorem'):
    text=(SRC/(file+'.lean')).read_text()
    m=re.search(r'(?m)^(?:@\[[^\n]*\]\s*)?'+kind+r'\s+'+re.escape(name)+r'\b',text)
    assert m,(file,name,kind)
    end=boundary.search(text,m.end())
    return text[m.start():end.start() if end else len(text)].strip()

def definitions(file):
    text=(SRC/(file+'.lean')).read_text()
    result=[]
    for m in re.finditer(r'(?m)^(inductive|def|abbrev)\s+([\w]+)\b',text):
        result.append((m.group(2),command(file,m.group(2),m.group(1))))
    return result

lawdefs=definitions('Law')
shared=['namespace InfinitePrefix',lawdefs[0][1],'namespace Law','variable {α β γ : Type}']
shared += [decl for _,decl in lawdefs[1:]]
shared += ['end Law','open Law']
def_inventory=[{'source':'Law.lean','name':n,'namespace':'InfinitePrefix' if n=='Law' else 'InfinitePrefix.Law'} for n,_ in lawdefs]
for file in FILES[1:]:
    for name,decl in definitions(file):
        shared.append(decl)
        def_inventory.append({'source':file+'.lean','name':name,'namespace':'InfinitePrefix'})
shared += ['end InfinitePrefix']
shared_text='\n\n'.join(shared)

TARGETS=[
('Words','inverse_nat_pow_chord','x r hx1 hx2','Lemma 2: endpoint chord'),
('Words','step_inverse_moment','p s r w hp0 hp1 hs0 hs1 hw','Lemma 2: actual-word inverse moment'),
('Clades','clade_inverse_moment','p s r h w hp0 hp1 hs0 hs1 hw','Lemma 2: iterated clade potential'),
('Clades','four_bad_bound','p s h k r b hp0 hp1 hs0 hs1','Lemma 3: all-leaf coverage'),
('Quartets','family_domination','p s h twist b f hp0 hp1 hs0 hs1 hf','Lemma 4: six quiet top edges'),
('Quartets','prefix_absorbs_tail','h k a b ha','Lemma 4: literal prefix absorption'),
('Quartets','observed_domination','p s h k twist f hp0 hp1 hs0 hs1 hf','Lemma 4: actual full-word law domination'),
('Quartets','common_mass_lower','p s h k r hp0 hp1 hs0 hs1','Lemma 4: common subexperiment mass'),
('Quartets','prefix_testing_bound','p s h k r decision hp0 hp1 hs0 hs1 hdec0 hdec1','Theorem 1: randomized finite-prefix bound'),
('Consistency','step_append_expect','p s u v f','Section 4: exact word concatenation'),
('Consistency','independent_channel_interchange','d e f','Section 4: independent-draw ordering'),
('Consistency','family_good','p s h twist b','Section 4: nonempty genealogical families'),
('Consistency','rootLaw_good','p s h k twist','Section 4: first k root sites suffice'),
('Consistency','rootLaw_add_expect','p s h k l twist f','Section 4: root-family concatenation'),
('Consistency','prefix_projective_consistency','p s h k l twist f','Theorem 1: exact infinite-prefix law'),
('Consistency','necessary_prefix_budget','p s h k r decision hp0 hp1 hs0 hs1 hdec0 hdec1 hsmall','Theorem 1: necessary prefix budget'),
('Constants','illustrative_contraction','','Corollary 5: exact contraction'),
('Constants','illustrative_overlap','','Corollary 5: exact overlap'),
('Constants','illustrative_ks','','Corollary 5: strict source threshold'),
('Constants','near_parameter_bounds','r','Corollary 6: admissible fixed parameters'),
('Constants','near_contraction','r','Corollary 6: exact near-linear contraction'),
('Constants','near_below_ks','r','Corollary 6: strict source threshold'),
('Constants','near_overlap_formula','r','Corollary 6: common component'),
('Constants','near_linear_prefix_bound','r h k decision hdec0 hdec1','Corollary 6: finite geometric bound'),
('Constants','near_linear_exponent_choice','γ hγ','Corollary 6: integer exponent choice'),
]
headers=[];solutions=[]
for file,name,args,source in TARGETS:
    decl=command(file,name)
    header=decl[:decl.index(':=')].rstrip()
    headers.append(header+' := by\n  sorry')
    solutions.append(header+' := by\n  exact InfinitePrefix.'+name+(' '+args if args else ''))
preamble='import Mathlib\n\nnoncomputable section\nattribute [local instance] Classical.propDecidable\n\n'
wrapper='namespace InfinitePrefixChallenge\nopen InfinitePrefix InfinitePrefix.Law\n\n'
(DEST/'Challenge.lean').write_text(preamble+'-- BEGIN SHARED DEFINITIONS\n'+shared_text+'\n-- END SHARED DEFINITIONS\n\n'+wrapper+'\n\n'.join(headers)+'\n\nend InfinitePrefixChallenge\n')
(DEST/'Solution.lean').write_text('import InfinitePrefix.Main\n\nnoncomputable section\nattribute [local instance] Classical.propDecidable\n\n'+wrapper+'\n\n'.join(solutions)+'\n\nend InfinitePrefixChallenge\n')
config={'challenge_module':'InfinitePrefix.Challenge','solution_module':'InfinitePrefix.Solution','theorem_names':['InfinitePrefixChallenge.'+name for _,name,_,_ in TARGETS],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(DEST/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
(ROOT/'checks'/'target_inventory.json').write_text(json.dumps([{'name':'InfinitePrefixChallenge.'+name,'source_module':'InfinitePrefix.'+file,'paper':paper} for file,name,_,paper in TARGETS],indent=2)+'\n')
(ROOT/'checks'/'definition_inventory.json').write_text(json.dumps(def_inventory,indent=2)+'\n')
assert sum('sorry' in h for h in headers)==len(TARGETS)
for file in SRC.glob('*.lean'):
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',file.read_text()),file
assert 'sorry' not in (DEST/'Solution.lean').read_text()
print(json.dumps({'targets':len(TARGETS),'copied_definition_commands':len(def_inventory),'status':'passed','scope':'source parity'},indent=2))
