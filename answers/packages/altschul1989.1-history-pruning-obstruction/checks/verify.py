#!/usr/bin/env python3
"""Exact finite mathematics and static package checks; never invokes Lean.

The scorer projects actual alignment columns. It does not read the exposure
identity as its scoring rule. This separation catches memory / double-gap
mistakes and the strict incumbent-threshold issue.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from independent_projection_audit import verify, score, columns

ROOT = Path(__file__).resolve().parent.parent

@lru_cache(None)
def paths(state):
    """All nonempty-column alignments of length-two rows, by consumed counts."""
    n = len(state)
    if all(k == 2 for k in state):
        return ((),)
    result = []
    for mask in range(1, 1 << n):
        active = [i for i in range(n) if mask >> i & 1]
        if any(state[i] == 2 for i in active):
            continue
        col = tuple(('z' if state[i] == 1 else f'x{i}')
                    if i in active else None for i in range(n))
        nxt = tuple(state[i] + (i in active) for i in range(n))
        result.extend((col,) + suffix for suffix in paths(nxt))
    return tuple(result)


def exact_minimum_checks():
    reports = []
    parameters = [(F(0), F(0), F(0)), (F(0), F(1), F(1)),
                  (F(1), F(0), F(1, 2)), (F(1), F(1), F(4)),
                  (F(1), F(1), F(7, 2)), (F(2), F(3, 2), F(13, 2))]
    assert len(paths((0, 0))) == 13
    for n in (2, 3):
        actual = paths((0,) * n)
        for g, e, s in parameters:
            values = [score(a, g, e, s) for a in actual]
            expected = s * (n*(n-1)//2)
            assert min(values) == expected
            reports.append({'rows': n, 'g': str(g), 'e': str(e), 's': str(s),
                            'actual_alignments': len(actual),
                            'minimum': str(min(values))})
    return reports


def incumbent_checks():
    reports = []
    for n in (2, 3, 4, 5, 8, 17, 32):
        for g, e in ((F(1), F(1)), (F(1), F(0)), (F(2), F(3, 2))):
            delta = g / n
            s = 2*(g+e)-delta
            a = columns(tuple(range(n))) + [
                tuple('z' if i == n-1 else None for i in range(n)),
                tuple(None if i == n-1 else 'z' for i in range(n))]
            observed = score(a, g, e, s)
            baseline = 2*(g+e)*(n*(n-1)//2)
            expected = baseline + (g+2*e)*(n-1)
            assert observed == expected and baseline < observed
            optimum = s * (n*(n-1)//2)
            if g == e == 1:
                assert observed / optimum == 1 + F(7, 4*n-1)
            reports.append({'rows': n, 'g': str(g), 'e': str(e),
                            'delta': str(delta), 'feasible_score': str(observed),
                            'ratio_to_optimum': str(observed / optimum)})
    return reports


def no_comments(text):
    # There are no nested block comments in this development.
    text = re.sub(r'/\-[\s\S]*?\-/', '', text)
    return re.sub(r'--[^\n]*', '', text)


def signature(text, name):
    m = re.search(r'^theorem ' + re.escape(name) + r'\b([\s\S]*?)\s*:=', text, re.M)
    assert m, name
    return re.sub(r'\s+', ' ', ('theorem ' + name + m.group(1)).strip())


def static_checks():
    pal = ROOT/'lean/palomar/HistoryPruning'
    challenge = (pal/'Challenge.lean').read_text()
    solution = (pal/'Solution.lean').read_text()
    definitions = (ROOT/'lean/HistoryPruning/Defs.lean').read_text()
    start, end = '-- BEGIN SHARED DEFINITIONS\n', '-- END SHARED DEFINITIONS\n'
    block = lambda s: s[s.index(start):s.index(end)+len(end)]
    assert block(challenge) == block(definitions)
    imports = re.findall(r'^(?:public )?import ([^\n]+)', challenge, re.M)
    assert imports == ['Mathlib'], imports
    assert 'Challenge' not in '\n'.join(re.findall(r'^import (.+)', solution, re.M))
    config = json.loads((pal/'comparator.json').read_text())
    mapping = json.loads((ROOT/'checks/target-map.json').read_text())
    assert config['theorem_names'] == [item['target'] for item in mapping.values()]
    for name, item in mapping.items():
        expected = signature((ROOT/item['source']).read_text(), name)
        assert signature(challenge, name) == expected
        assert signature(solution, name) == expected
    proof_files = list((ROOT/'lean/HistoryPruning').glob('*.lean')) + [pal/'Solution.lean']
    for p in proof_files:
        code = no_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', code), p
    holes = len(re.findall(r'\bsorry\b', no_comments(challenge)))
    assert holes == len(mapping)
    assert not re.search(r'\b(axiom|admit|native_decide|unsafe)\b', no_comments(challenge))
    import yaml
    import jsonschema
    metadata = yaml.safe_load((pal/'formalization.yaml').read_text())
    schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert metadata['alignment']['original_question_status'] == 'Partial'
    alignment = metadata['alignment']
    checks = alignment['checks']
    assert alignment['status'] == 'lean-verified'
    assert checks['compilation'] == checks['kernel'] == 'passed'
    for key in ('comparator', 'nanoda'):
        assert checks[key] in {'not-run', 'passed', 'failed'}
    return {'definition_copy': 'exact', 'matching_target_signatures': len(mapping),
            'independent_challenge': True, 'intentional_challenge_holes': holes,
            'proof_files_scanned': len(proof_files), 'proof_admissions': 0,
            'schema_v0_4': 'valid', 'recorded_checks': {
                key: checks[key] for key in ('compilation', 'kernel', 'comparator', 'nanoda')
            }}


def main():
    history_reports = []
    for n in range(2, 5):
        for delta in sorted({F(0), F(1, 2), F(1, 100), F(1, n)}):
            history_reports.append(verify(n, delta))
    results = {'verification_kind': 'finite exact-rational and static source checks',
               'histories': history_reports,
               'exposure_comparisons': sum(x['exact_comparisons'] for x in history_reports),
               'all_pair_paths_and_small_global_optima': exact_minimum_checks(),
               'actual_incumbent_alignments': incumbent_checks(),
               'static': static_checks()}
    out = ROOT/'checks/verification.json'
    out.write_text(json.dumps(results, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'exposure_comparisons': results['exposure_comparisons'],
                      'history_counts': [3, 13, 75],
                      'pair_paths': len(paths((0, 0))),
                      'three_row_alignments': len(paths((0, 0, 0))),
                      'incumbent_cases': len(results['actual_incumbent_alignments']),
                      'static': results['static']}, indent=2))

if __name__ == '__main__':
    main()
