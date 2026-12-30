#!/usr/bin/env python3
"""Compare the literal return and scan algorithms with regular expression matching."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isclose, sqrt
import json
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from rtd_mosaic import Moments, long_run_sequence, run_formula, scan, profile


def regex_gaps(s, w):
    pieces = re.sub(w, "#", s).split("#")
    return list(map(len, pieces[1:-1]))


def moment(gaps):
    return Moments(len(gaps), sum(gaps), sum(x*x for x in gaps))


def brute_profile(s, k):
    return {"".join(w): tuple(sorted(regex_gaps(s, "".join(w))))
            for w in product("AC", repeat=k)}


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    counts = Counter()
    # Formula verified independently by Python's regex matching convention.
    for K in range(1, 5):
        for L in (K, K+1):
            for r in range(6):
                for a in product(range(K, K+3), repeat=r):
                    s = long_run_sequence(L, list(a))
                    for k in range(1, K+1):
                        for w in product("AC", repeat=k):
                            w = "".join(w)
                            assert Counter(regex_gaps(s,w)) == run_formula(L,list(a),w), (K,L,a,w)
                            counts["literal_formula_pairs"] += 1
                    counts["run_genomes"] += 1
    assert profile("ACGT", 1) == profile("A", 1) == {}
    assert profile("AA", 1) == {"A": (0,)}
    for seq in ("", "C", "CCCCCCCC", "ACGTGTGT", "CACAAAAAC", "TCGGGGGC"):
        for k in range(1, 5):
            expected = {}
            for word in map("".join, product("ACGT", repeat=k)):
                if (gaps := regex_gaps(seq, word)):
                    expected[word] = tuple(sorted(gaps))
            assert profile(seq, k) == expected
    # Complete fibre equality, both directions, all pairs in each small class.
    for K in (1,2,3):
        L = K + 1
        r = 5
        a_lists = list(product((K,K+1,K+2), repeat=r))
        profiles = {a: tuple(tuple(sorted(brute_profile(long_run_sequence(L,list(a)),k).items()))
                            for k in range(1,K+1)) for a in a_lists}
        for a in a_lists:
            for b in a_lists:
                expected = Counter(a) == Counter(b) and (K == 1 or (a[0],a[-1]) == (b[0],b[-1]))
                assert (profiles[a] == profiles[b]) == expected, (K,a,b)
                counts["fibre_pairs"] += 1
    # Fixed parents, equal-coordinate single crossover, all complete RTDs.
    for K in range(1,9):
        s,t,L=K,K+1,K
        pa=[s,s,t,s,t,s]; qa=[s,t,s,t,s,s]; ra=[s,s,t,t,s,s]
        p,q,r=(long_run_sequence(L,a) for a in (pa,qa,ra))
        cut=7*K+1
        assert r == p[:cut] + q[cut:] and r not in (p,q) and len(p)==len(q)==len(r)==13*K+2
        for k in range(1,K+1):
            assert brute_profile(p,k)==brute_profile(q,k)==brute_profile(r,k)
            counts["mosaic_profile_equalities"] += 1
        counts["literal_single_crossover_witnesses"] += 1
    # Exhaustive scan comparison against independent full-regex recomputation.
    for n in range(0,10):
        for letters in product("AC",repeat=n):
            seq="".join(letters)
            for k in range(1,5):
                got=scan(seq,k,snapshots=True)
                original=scan(seq,k,metric="mean-sd")["rows"]
                assert got["component_updates"] <= 2*n
                words=set(seq[p:p+k] for p in range(n-k+1))
                for row in got["rows"]:
                    b=row["breakpoint"]
                    score=Fraction(0)
                    mean_sd=0.0
                    for w in words:
                        l=moment(regex_gaps(seq[:b],w)); r=moment(regex_gaps(seq[b:],w))
                        assert row["left"][w]==l and row["right"][w]==r,(seq,k,b,w)
                        ml,vl=l.mean_variance();mr,vr=r.mean_variance()
                        score+=(ml-mr)**2+(vl-vr)**2
                        mean_sd+=float((ml-mr)**2)+(sqrt(vl)-sqrt(vr))**2
                        counts["scan_word_comparisons"]+=1
                    assert row["score"]==score
                    assert isclose(original[b]["score"], mean_sd, rel_tol=1e-12, abs_tol=1e-12)
                    counts["scan_breakpoints"]+=1
                counts["scan_sequences"]+=1
    # The suffix can start a fresh greedy phase.
    seq="AAAAAAA"
    assert [m.start() for m in re.finditer("AAA",seq)]==[0,3]
    assert [m.start()+1 for m in re.finditer("AAA",seq[1:])]==[1,4]
    result={"status":"passed","counts":dict(sorted(counts.items())),
            "scope":"literal gap multisets, fixed-separator fibres and breakpoint summaries"}
    destination=Path(__file__).with_name("verification.json")
    assert json.loads(destination.read_text()) == result
    print("PASS literal formulas, fibres, splices and scan summaries")


if __name__=="__main__":
    main()
