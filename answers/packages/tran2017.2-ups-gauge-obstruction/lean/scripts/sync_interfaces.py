#!/usr/bin/env python3
"""Build independent interfaces from concrete definitions and signatures."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[2]
MAIN=ROOT/'lean/UPSGauge/Main.lean'
TARGETS='''score_le_optimum nw_attained score_gauge score_order_gauge nw_gauge
partition_bound partitionTerms_gauge nonpositive_branch_skipped ups_nonpositive
exists_flat_finite_family family_zero_of_pair_zero weighted_order_gauge
regret_nonnegative regret_zero_iff regret_gauge regret_projection regret_order
projectedDeficit_nonnegative projectedDeficit_bounds projectedDeficit_regret_bounds
projectedDeficit_zero_iff projectedDeficit_certifies_iff projectedDeficit_gauge projectedDeficit_projection
projectedDeficit_blank_insert witness_rows witness_base_values witness_conventional_signs
witness_positive_optima witness_ups_values strict_gauge_reversal witness_true_gap witness_true_preference
witness_repaired_values witness_padding_changes_ups witness_msa_valid witness_msa_ups_values
witness_msa_strict_reversal witness_msa_true_gap
replicated_valid mixed_pos replicated_values replicated_reversal replicated_deficit'''.split()


def without_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if depth:
            if s.startswith('/-',i):depth+=1;i+=2
            elif s.startswith('-/',i):depth-=1;i+=2
            else:
                if s[i]=='\n':out.append('\n')
                i+=1
        elif s.startswith('/-',i):depth=1;i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    assert depth==0
    return ''.join(out)


def declarations(s):
    s=without_comments(s)
    pat=re.compile(r'(?m)^(?:@\[[^\n]+\]\s*)?(theorem|def|abbrev|structure)\s+(\w+)')
    ms=list(pat.finditer(s));out=[]
    for k,m in enumerate(ms):
        end=ms[k+1].start() if k+1<len(ms) else s.index('\nend ',m.end())
        out.append((m.group(1),m.group(2),s[m.start():end].strip()))
    return out


def build():
    source=MAIN.read_text();decls=declarations(source)
    names={n for k,n,t in decls if k=='theorem'}
    assert set(TARGETS)<=names
    prefix='module\npublic import Mathlib\n\n@[expose] public section\n\nnamespace UPSGaugeChallenge\n\nopen scoped BigOperators\n\n'
    chunks=[];defs=[]
    for kind,name,text in decls:
        if kind=='theorem':
            if name in TARGETS:chunks.append(text.split(':=',1)[0].rstrip()+' := by\n  sorry')
        else:
            chunks.append(text);defs.append(name)
    out=ROOT/'lean/palomar/UPSGauge';out.mkdir(parents=True,exist_ok=True)
    (out/'Challenge.lean').write_text(prefix+'\n\n'.join(chunks)+'\n\nend UPSGaugeChallenge\n')
    (out/'Solution.lean').write_text(source.replace('namespace UPSGauge','namespace UPSGaugeChallenge').replace('end UPSGauge','end UPSGaugeChallenge'))
    config={'challenge_module':'UPSGauge.Challenge','solution_module':'UPSGauge.Solution',
      'theorem_names':['UPSGaugeChallenge.'+x for x in TARGETS],
      'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    (out/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
    fixed={'namespace':'UPSGaugeChallenge','role':'Concrete definitions shared with the Challenge',
      'definitions':[{'name':'UPSGaugeChallenge.'+n,
                      'declaration_sha256':hashlib.sha256(t.encode()).hexdigest()}
                     for k,n,t in decls if k!='theorem']}
    (out/'fixed_definitions.json').write_text(json.dumps(fixed,indent=2)+'\n')
    audit='import UPSGauge.Main\n\n'+''.join('#print axioms UPSGauge.'+x+'\n' for x in TARGETS)
    (ROOT/'lean/scripts/Audit.lean').write_text(audit)
    print(json.dumps({'targets':len(TARGETS),'fixed_definitions':len(defs),'solution':'complete independent proof replay'}))

if __name__=='__main__':build()
