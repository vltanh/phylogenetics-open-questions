#!/usr/bin/env python3
"""Regenerate the independent Challenge and proved Solution signatures."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAMES = [
 'nj_identity', 'reduced_linear', 'reduced_expansion', 'nj_uniform_bound',
 'coefficient_mass', 'coefficient_energy', 'infinity_sharp',
 'variance_bound', 'singleton_variance', 'cherry_leaf_variance',
 'quadratic_bound', 'quadratic_identity', 'budget_bound', 'cherry_exact', 'correlation_threshold',
 'witness_psd', 'witness_attains', 'witness_diagonal', 'witness_offdiagonal',
 'witness_quadratic', 'balanced_q', 'balanced_v', 'balanced_pair_variance',
 'comb_q', 'comb_v', 'comb_persistent', 'variance_change', 'dissipation_iff', 'nonmonotone',
]

def header(source, name):
    m = re.search(r'^theorem '+re.escape(name)+r'\b([\s\S]*?) := by', source, re.M)
    assert m, name
    return 'theorem '+name+m.group(1)

def args(h, name):
    text = h[len('theorem '+name):]
    out = []
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        if text[i] == ':':
            break
        assert text[i] in '({', (name, text[i:])
        start = i
        stack = [text[i]]
        i += 1
        while stack:
            if text[i] in '({[':
                stack.append(text[i])
            elif text[i] in ')}]':
                stack.pop()
            i += 1
        content = text[start+1:i-1]
        out.extend(content.split(':', 1)[0].split())
    return out

def main():
    source = (ROOT/'NJError/Main.lean').read_text()
    defs = (ROOT/'NJError/Defs.lean').read_text()
    shared = defs.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]
    intro = '\nnamespace NJErrorChallenge\nopen NJError\nopen scoped BigOperators Matrix\nnoncomputable section\n\n'
    challenge = 'import Mathlib\n\n/-! Independent specification; deliberate theorem holes. -/\n\n-- BEGIN SHARED DEFINITIONS\n'+shared+'-- END SHARED DEFINITIONS\n'+intro
    solution = 'import NJError.Main\n\n/-! Proofs against the exact independent Challenge signatures. -/\n'+intro
    for name in NAMES:
        h = header(source, name)
        challenge += h+' := by\n  sorry\n\n'
        proof = ' '.join(['exact', '@NJError.'+name, *args(h, name)])
        solution += h+' := by\n  '+proof+'\n\n'
    challenge += 'end\n\nend NJErrorChallenge\n'
    solution += 'end\n\nend NJErrorChallenge\n'
    (ROOT/'palomar/NJError/Challenge.lean').write_text(challenge)
    (ROOT/'palomar/NJError/Solution.lean').write_text(solution)
    comparator = dict(challenge_module='NJError.Challenge', solution_module='NJError.Solution',
        theorem_names=['NJErrorChallenge.'+n for n in NAMES], definition_names=[],
        permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'], enable_nanoda=True)
    (ROOT/'palomar/NJError/comparator.json').write_text(json.dumps(comparator, indent=2)+'\n')
    audit = 'import NJError.Main\n\n'+'\n'.join('#print axioms NJError.'+n for n in NAMES)+'\n'
    (ROOT/'scripts/Audit.lean').write_text(audit)
    print(f'Generated {len(NAMES)} exact statement pairs; no Lean invocation.')

if __name__ == '__main__':
    main()
