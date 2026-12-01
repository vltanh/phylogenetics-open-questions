#!/usr/bin/env python3
"""Targeted exact checks for the full BHV median formulation; no Lean build."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import json
import random
import sys

sys.dont_write_bytecode = True
from median_misocp import (parse, replay, replay_axis_dual, origin_certificate,
                           threshold, rational)

ROOT = Path(__file__).resolve().parent


def rejected(fn):
    try:
        fn()
    except (AssertionError, ValueError, TypeError, KeyError):
        return True
    raise AssertionError("An altered certificate was accepted")


def run():
    rng = random.Random(2008002)
    for _ in range(300):
        M = [Q(rng.randrange(6), rng.randrange(1, 6)) for _ in range(5)]
        x = [Q(rng.randrange(12), rng.randrange(1, 6)) for _ in M]
        y = [Q(rng.randrange(12), rng.randrange(1, 6)) for _ in M]
        xx = [min(a, b) for a, b in zip(x, M)]
        yy = [min(a, b) for a, b in zip(y, M)]
        assert sum((a-b)**2 for a, b in zip(xx, yy)) <= sum((a-b)**2 for a, b in zip(x, y))
        H = 1+sum(a*a for a in M)
        assert sum((a-b)**2 for a, b in zip(xx, yy)) <= H*H

    D = parse(json.loads((ROOT/'example-nonbook-exact.json').read_text()))
    upper = json.loads((ROOT/'nonbook-upper.json').read_text())
    dual = json.loads((ROOT/'nonbook-dual.json').read_text())
    assert D.bad == [(0, 1), (0, 2), (2, 3)]
    # No universal common axis; nonadjacency is not transitive, so this is
    # not a complete multipartite incompatibility graph of normal pages.
    assert all(any(e in pair for pair in D.bad) for e in range(D.m))
    bad = {frozenset(p) for p in D.bad}
    assert frozenset((1, 3)) not in bad and frozenset((3, 0)) not in bad and frozenset((1, 0)) in bad
    exact_nonbook = replay_axis_dual(D, dual, upper)
    assert exact_nonbook['exact_global_optimum'] and exact_nonbook['objective_lower'] == '10'
    assert exact_nonbook['strict_threshold_infeasible_below'] == '10'

    altered = deepcopy(upper); altered['nodes'][0][0][1] = '2'
    rejected(lambda: replay(D, altered))
    altered = deepcopy(upper); altered['masks'][0][0][0] = True
    rejected(lambda: replay(D, altered))
    altered = deepcopy(upper); altered['tau'][0][0] = '1'
    rejected(lambda: replay(D, altered))
    altered = deepcopy(dual); altered['coefficients'][0][0] = '-3/5'
    rejected(lambda: replay_axis_dual(D, altered))
    altered = deepcopy(dual); altered['objective_lower'] = '11'
    rejected(lambda: replay_axis_dual(D, altered))

    degenerate_cases = [
        {'taxa': ['a','b','c','d'], 'trees': []},
        {'taxa': ['a','b','c','d'], 'trees': [{'edges': []}, {'edges': []}]},
        {'taxa': ['a','b','c','d'], 'trees': [{'weight': 0, 'edges': [{'split':['a','b'],'length':2}]}]},
        {'taxa': ['a','b'], 'rooted': True, 'include_pendant': True,
         'trees': [{'edges':[{'split':['a'],'length':'3/2'}]}]},
    ]
    for raw in degenerate_cases:
        d = parse(raw)
        cert = origin_certificate(d)
        replay(d, cert)
        if not d.n or not d.m or all(w == 0 for w in d.weight):
            assert cert['objective_upper'] == '0'
    rejected(lambda: rational(.1))
    rejected(lambda: parse({'taxa':['a','b','c','d'], 'trees':[{'weight':-1}]}))
    rejected(lambda: parse({'taxa':['a','b','c','d'], 'trees':[{'edges':[
        {'split':['a','b'],'length':1}, {'split':['a','c'],'length':1}]}]}))

    tripod = parse(json.loads((ROOT/'example-tripod.json').read_text()))
    strict = threshold(tripod, Q(3), strict=True, timeout_ms=15000)
    weak = threshold(tripod, Q(3), strict=False, timeout_ms=15000)
    assert strict['status'] == 'unsat', strict
    assert weak['status'] == 'sat', weak
    # Keep the report concise; the complete model is reproducibly exportable.
    weak.pop('exact_algebraic_witness', None)

    numeric = json.loads((ROOT/'general-numerical-upper.json').read_text())
    numeric_input = parse(json.loads((ROOT/'example-general.json').read_text()))
    replay(numeric_input, numeric)
    note = json.loads((ROOT/'nra-runtime-note.json').read_text())
    assert note['status'] == 'unknown' and note['reason'] == 'timeout'
    assert note['input_sha256'] == D.digest()
    return {'status':'passed', 'formal_execution':'recorded separately in VERIFICATION.md; this checker does not execute Lean',
            'rational_clipping_and_cap_trials':300,
            'exact_nonbook_instance':exact_nonbook, 'nonbook_model_size':D.sizes(),
            'altered_certificate_rejections':5, 'degenerate_input_cases':4,
            'invalid_input_rejections':3, 'tripod_strict_nra':strict, 'tripod_weak_nra':weak,
            'other_nonbook_rational_upper':numeric['objective_upper'],
            'archived_nra_runtime_note':note,
            'boundary':'The nonbook optimum uses exact rational primal/dual replay. NRA unknown is no certificate. The general QE optimizer is not implemented here; formal verification is recorded separately.'}


if __name__ == '__main__':
    report = run()
    (ROOT/'global-verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))
