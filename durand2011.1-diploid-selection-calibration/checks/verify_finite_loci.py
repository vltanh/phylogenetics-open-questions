#!/usr/bin/env python3
"""Independent exhaustive-word checks of the finite-locus extension; no Lean invocation."""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from finite_loci import count_law, conditional_mean_fast, report, selected_trial, signed_count_moments

counts = defaultdict(int)


def word_law(trials):
    law = defaultdict(F)
    for word in product(range(3), repeat=len(trials)):
        probability = F(1)
        na = nb = 0
        for outcome, (a, b) in zip(word, trials):
            if outcome == 0:
                probability *= 1-a-b
            elif outcome == 1:
                probability *= a
                na += 1
            else:
                probability *= b
                nb += 1
        law[na, nb] += probability
        counts["ternary_words"] += 1
    return {key: value for key, value in law.items() if value}


def reciprocal(probabilities, offset=1):
    total = F(0)
    for mask in product((0, 1), repeat=len(probabilities)):
        mass = F(1)
        for bit, p in zip(mask, probabilities):
            mass *= p if bit else 1-p
        total += mass / (offset + sum(mask))
    return total


def gap(probabilities):
    total = F(0)
    for mask in product((0, 1), repeat=len(probabilities)):
        mass = F(1)
        for bit, p in zip(mask, probabilities):
            mass *= p if bit else 1-p
        k = sum(mask)
        total += mass / ((k+1)*(k+2))
    return total


def audit(trials):
    law = word_law(trials)
    assert law == count_law(trials)
    assert sum(law.values()) == 1
    probability, signed = signed_count_moments(trials)
    for m in range(len(trials)+1):
        assert probability[m] == sum((p for (a,b),p in law.items() if a+b == m), F(0))
        assert signed[m] == sum(((a-b)*p for (a,b),p in law.items() if a+b == m), F(0))
    Z = 1-law.get((0,0), F(0))
    if not Z:
        assert conditional_mean_fast(trials) is None
        assert report(trials)["conditional_mean"] is None
        counts["undefined_experiments"] += 1
        return
    mean = sum((F(a-b,a+b)*p for (a,b),p in law.items() if a+b), F(0)) / Z
    assert mean == conditional_mean_fast(trials)
    t = [a+b for a,b in trials]
    d = [(a-b)/(a+b) if a+b else F(0) for a,b in trials]
    e = [reciprocal(t[:i]+t[i+1:]) for i in range(len(t))]
    assert sum((ti*ei for ti,ei in zip(t,e)), F(0)) == Z
    assert mean == sum((ti*di*ei for ti,di,ei in zip(t,d,e)), F(0))/Z
    T = sum(t)
    population = sum((ti*di for ti,di in zip(t,d)), F(0))/T
    bias_sum = F(0)
    for i in range(len(t)):
        for j in range(i+1, len(t)):
            rest = [ti for k,ti in enumerate(t) if k not in (i,j)]
            kernel = gap(rest)
            assert kernel > 0
            assert e[i]-e[j] == (t[i]-t[j])*kernel
            bias_sum += t[i]*t[j]*(d[i]-d[j])*(t[i]-t[j])*kernel
            counts["leave_two_out_pairs"] += 1
    assert mean-population == bias_sum/(T*Z)
    for threshold in (F(-1), F(-1,3), F(0), F(1,3), F(1)):
        result = report(trials, threshold)
        upper = sum((p for (a,b),p in law.items() if a+b and F(a-b,a+b)>=threshold), F(0))/Z
        lower = sum((p for (a,b),p in law.items() if a+b and F(a-b,a+b)<=threshold), F(0))/Z
        assert F(result["conditional_upper_tail"]) == upper
        assert F(result["conditional_lower_tail"]) == lower
        counts["exact_tail_comparisons"] += 1
    counts["finite_experiments"] += 1


# Exhaustive small experiments include certain information, one-sided outcomes,
# zero-information loci, and genuinely heterogeneous ternary probabilities.
choices = [(F(0),F(0)), (F(1),F(0)), (F(0),F(1)),
           (F(1,2),F(1,2)), (F(1,7),F(2,7)), (F(3,5),F(1,10))]
for n in range(4):
    for trials in product(choices, repeat=n):
        audit(list(trials))
for shift in range(len(choices)):
    audit([choices[(shift+i)%len(choices)] for i in range(5)])

# Genotype-model experiments use nonconstant frequencies, P3 frequencies, and
# diverse dominance regimes; the final contrast-difference factorization is checked.
fitnesses = [(F(1),F(2),F(1)), (F(1),F(2),F(4)), (F(3),F(1),F(2)),
             (F(2),F(3),F(7)), (F(3),F(3),F(3))]
xs = [F(1,10),F(1,3),F(1,2),F(7,10),F(9,10)]
for fitness in fitnesses:
    a,h,b = fitness
    for shift in range(5):
        loci = [(xs[(shift+i)%5], F(i+1,5)) for i in range(4)]
        trials = [selected_trial(a,h,b,x,z) for x,z in loci]
        audit(trials)
        for i,(x,z) in enumerate(loci):
            assert 0 <= sum(trials[i]) <= 1
            for j,(y,w) in enumerate(loci):
                dx=(trials[i][0]-trials[i][1])/sum(trials[i])
                dy=(trials[j][0]-trials[j][1])/sum(trials[j])
                sx=(h+a)*(1-x)+(b+h)*x
                sy=(h+a)*(1-y)+(b+h)*y
                assert dx-dy == 2*(a*b-h*h)*(x-y)/(sx*sy)
                counts["common_fitness_pairs"] += 1

# An open family in z and a separate frequency interval, both with common fitnesses.
for z in [F(i,100) for i in range(1,101)] + [F(52,189),F(9,10)]:
    trials = [selected_trial(F(1),F(2),F(1),x,z) for x in (F(1,10),F(7,10))]
    result = report(trials)
    assert F(result["ratio_of_expected_counts"]) == F(13,4695)
    assert F(result["conditioning_probability"]) == z*(11268-1701*z)/16756
    assert F(result["conditional_mean"]) == (52-189*z)/(18780-2835*z)
    assert (F(result["conditional_mean"])<0) == (z>F(52,189))
    counts["biological_sign_family"] += 1
for j in range(101):
    x = F(69,100)+F(j,10000)
    trials = [selected_trial(F(1),F(2),F(1),y,F(1)) for y in (F(1,10),x)]
    result = report(trials)
    assert F(result["ratio_of_expected_counts"]) > 0
    assert F(result["conditional_mean"]) < 0
    counts["biological_frequency_interval"] += 1
witness = report([selected_trial(F(1),F(2),F(1),x,F(9,10)) for x in (F(1,10),F(7,10))])
assert witness["conditional_mean"] == "-1181/162285"
assert witness["conditioning_probability"] == "876339/1675600"

result = {"status":"PASS", "arithmetic":"exact fractions.Fraction", "counts":dict(counts),
          "interior_witness":witness, "Lean_compiled":False}
(ROOT/"checks/FINITE_RESULTS.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))
