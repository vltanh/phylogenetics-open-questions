#!/usr/bin/env python3
"""Generate or check independent canonical definitions and exact target signatures."""
from pathlib import Path
import json, re, sys
ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
 'rectangle_lt': ('Convex', 'hf ha hb hc hd hab hcd'),
 'rectangle_eq_iff': ('Convex', 'hf ha hb hc hd'),
 'rectangle_reverse_iff': ('Convex', 'hf ha hb hc hd'),
 'weak_majorization': ('Convex', 'hf hm hu hv hw hz hs huz hvz'),
 'no_typeB': ('Obstructions', 'hf hm p q'),
 'oriented_obstruction': ('Obstructions', 'hf hm ha hb hc hd he hx hy hab hed h₂ h₃ h₄ heq'),
 'no_typeC': ('Obstructions', 'hf hm p q'),
 'no_power_pair': ('Obstructions', 'p q hr'),
 'normalize_dist': ('Gamma', 'p k g hk hg i j hij'),
 'offdiag_injective': ('Gamma', 'hs ht h'),
 'gamma_power': ('Gamma', 'hk hl ht hu h'),
 'no_gamma_pair': ('Gamma', 'p q hk hl hne'),
 'no_raw_gamma_pair': ('Gamma', 'p q hk hl hg hne'),
 'no_pairwise_pair': ('Gamma', 'p q hk hl hg hs ht hne'),
 'hereditary_obstruction': ('Gamma', 'D E v p q σ hD hE hn'),
 'pair_row_sum': ('Gamma', 'π hπ corr s'),
 'stationary_frequencies_identified': ('Gamma', 'π ρ hπ hρ c d h'),
}

def signature(name, module):
    text = (ROOT/'GammaTopology'/f'{module}.lean').read_text()
    match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by', text, re.M)
    if not match:
        raise RuntimeError(f'Cannot extract {module}.{name}')
    return match.group(0).removesuffix(' := by')

def outputs():
    defs = (ROOT/'GammaTopology/Defs.lean').read_text()
    challenge = ('-- Canonical definitions copied verbatim from GammaTopology/Defs.lean.\n'
                 '-- BEGIN SHARED DEFINITIONS\n'+defs+'-- END SHARED DEFINITIONS\n\n'
                 'namespace GammaTopologyChallenge\nopen GammaTopology\n\n')
    solution = ('import GammaTopology.Main\n\nset_option autoImplicit false\n'
                'namespace GammaTopologyChallenge\nopen GammaTopology\n\n')
    for name,(module,args) in TARGETS.items():
        sig = signature(name,module)
        challenge += sig+' := by\n  sorry\n\n'
        solution += sig+' := by\n  exact GammaTopology.'+name+' '+args+'\n\n'
    challenge += 'end GammaTopologyChallenge\n'
    solution += 'end GammaTopologyChallenge\n'
    comparator = {
        'challenge_module':'GammaTopology.Challenge',
        'solution_module':'GammaTopology.Solution',
        'theorem_names':['GammaTopologyChallenge.'+name for name in TARGETS],
        'definition_names':['GammaTopology.'+n for n in [
            'Quintet.dist','permB','permC','Matches','gammaCorr','GammaMatches','pairEntry',
            'revLeaf','swapB','Quintet.reverse','Quintet.normalize','RawGammaMatches','PairwiseMatches']],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }
    return {'Challenge.lean':challenge,'Solution.lean':solution,
            'comparator.json':json.dumps(comparator,indent=2,ensure_ascii=False)+'\n'}

def main():
    folder = ROOT/'palomar/GammaTopology'
    for filename,text in outputs().items():
        path = folder/filename
        if '--check' in sys.argv:
            assert path.read_text() == text, f'Snapshot mismatch: {path}'
        else:
            path.write_text(text)
    print(json.dumps({'status':'passed','targets':len(TARGETS),
                      'canonical_definitions':'exact source copy','signatures':'exact source copy',
                      'lean_compilation':'not run'}))

if __name__ == '__main__':
    main()
