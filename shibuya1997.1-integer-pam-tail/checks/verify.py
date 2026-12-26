#!/usr/bin/env python3
"""Independent exact finite-instance checks; these are not a Lean build."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from pam_tail import AlignmentDAG, Model, ExpPoly, sample_model, matpow, check_tail

COUNTS = {"polynomial_checks": 0, "matrix_entry_checks": 0,
          "alignment_instances": 0, "exact_time_checks": 0,
          "rejected_malformed_certificates": 0}


def brute(dag, t):
    """Enumerate actual columns and use P**t, independently of spectral polynomials."""
    P = matpow(dag.model.P, t)
    for i in range(dag.model.d):
        for j in range(dag.model.d):
            assert dag.model.table[i][j].eval(t) == P[i][j]/dag.model.pi[j]
            COUNTS["matrix_entry_checks"] += 1
    out = []

    def walk(pos, previous, score, masks):
        if pos == dag.lengths:
            out.append((score, tuple(masks)))
            return
        for mask in range(1, 1 << dag.k):
            if any((mask >> i & 1) and pos[i] == dag.lengths[i] for i in range(dag.k)):
                continue
            after = tuple(pos[i]+(mask >> i & 1) for i in range(dag.k))
            letters = [dag.seq[i][pos[i]] if mask >> i & 1 else None for i in range(dag.k)]
            hist, factor = list(previous), Q(1)
            for p, (i, j) in enumerate(dag.pairs):
                a, b = letters[i], letters[j]
                if a is None and b is None:
                    continue
                kind = 1 if a is None else (2 if b is None else 0)
                if kind:
                    x = dag.model.qextend if kind == previous[p] else dag.model.qopen
                else:
                    x = P[a][b]/dag.model.pi[b]
                hist[p] = kind
                factor *= x**dag.weights[p]
            walk(after, tuple(hist), score*factor, masks+[mask])
    walk((0,)*dag.k, (0,)*len(dag.pairs), Q(1), [])
    maximum = max(x for x, _ in out)
    return maximum, {p for x, p in out if x == maximum}, out


def graph_paths(dag, choices):
    def walk(v):
        if not dag.edges(v):
            return {()}
        return {(mask,)+p for mask, u, w in dag.edges(v)
                if mask in choices[v] for p in walk(u)}
    return walk(dag.source)


def polynomial_checks():
    polys = [ExpPoly(), ExpPoly.constant(2),
             ExpPoly.make([(1, 1), (-1, -1), (0, 12)]),
             ExpPoly.make([(1, "1/100"), ("1/2", -3), ("1/4", 2)]),
             ExpPoly.make([("-1/2", 3), ("1/2", -3)]),
             ExpPoly.make([(1, 2), (1, -2)])]
    for f, g in product(polys, repeat=2):
        for t in range(1, 10):
            assert (f*g).eval(t) == f.eval(t)*g.eval(t)
            COUNTS["polynomial_checks"] += 1
    for f in polys:
        for p in (1, 2):
            h = f.subsequence(2, p)
            c = h.tail_certificate()
            assert check_tail(h, c)
            for m in range(c["start"], c["start"]+12):
                assert h.eval(m) == f.eval(2*m+p)
                assert (h.eval(m) > 0)-(h.eval(m) < 0) == c["sign"]
                COUNTS["polynomial_checks"] += 1
    # Opposite bases collide after restriction; one parity is identically tied.
    f = ExpPoly.make([(1, 1), (-1, -1)])
    assert f.subsequence(2, 2) == ExpPoly()
    assert f.subsequence(2, 1) == ExpPoly.constant(2)


def malformed_checks(dag, good):
    bad = []
    x = deepcopy(good); x.update(potentials={}, choices={}, margins=[]); bad.append(x)
    x = deepcopy(good); x["potentials"].pop(dag.source); bad.append(x)
    x = deepcopy(good); x["margins"] = x["margins"][1:]; bad.append(x)
    x = deepcopy(good); x["margins"].append(x["margins"][0]); bad.append(x)
    x = deepcopy(good); x["choices"][dag.source] = (); bad.append(x)
    x = deepcopy(good); x["start"] = -1; bad.append(x)
    x = deepcopy(good); x["offset"] = 0; bad.append(x)
    x = deepcopy(good); x["step"] = True; bad.append(x)
    x = deepcopy(good); x["potentials"][dag.source] += ExpPoly.constant(1); bad.append(x)
    x = deepcopy(good); row = x["margins"][0]; x["margins"][0] = row[:-1]+(None,); bad.append(x)
    for x in bad:
        assert not dag.check_local_certificate(x)
        COUNTS["rejected_malformed_certificates"] += 1


def instance(modeldata, sequences, weights=None, times=(1, 2, 3, 4, 8)):
    dag = AlignmentDAG(Model(modeldata), sequences, weights)
    certs = [dag.tail(2, p) for p in (1, 2)]
    for c in certs:
        assert dag.check_local_certificate(c)
    cutoff = 2*max(c["start"] for c in certs)+2
    for t in sorted(set(times) | {cutoff, cutoff+1, cutoff+2}):
        val, opts, allpaths = brute(dag, t)
        score, choices = dag.exact(t)
        assert score == val
        assert graph_paths(dag, choices) == opts
        c = certs[0 if t % 2 else 1]
        if t >= 2*c["start"]+c["offset"]:
            assert graph_paths(dag, c["choices"]) == opts
        COUNTS["exact_time_checks"] += 1
    COUNTS["alignment_instances"] += 1
    return dag, certs


def main():
    polynomial_checks()
    for eigen in ("-3/4", "-1/2", "-1/5", "0", "1/3", "3/4"):
        data = sample_model(eigen)
        for seqs in (["A", "AB"], ["AB", "BA"], ["A", "B", "A"], ["", "AB"]):
            instance(data, seqs)
        data["gap_open_factor"], data["gap_extend_factor"] = "2/3", "4/5"
        instance(data, ["A", "B", "AB"], ["1/2", "2/3", 0], times=(1, 2, 5))
    dag, certs = instance(sample_model(), ["A", "AB"], times=range(1, 33))
    for c in certs:
        malformed_checks(dag, c)
    assert len(brute(dag, 1)[2]) == 5
    assert dag.one_alignment(certs[0]["choices"]) == ["-A", "AB"]
    assert dag.one_alignment(certs[1]["choices"]) == ["A-", "AB"]
    # Exact finite transient: tie between two gap paths at t=1, match from t=2.
    data = sample_model("1/2")
    data["gap_open_factor"] = data["gap_extend_factor"] = "3/4"
    transient, _ = instance(data, ["A", "B"])
    assert len(brute(transient, 1)[1]) == 2
    assert brute(transient, 2)[1] == {(3,)}
    constant = transient.tail(1, 1)
    assert constant["start"] == 1
    assert transient.check_local_certificate(constant)
    # Nonuniform stationary vector with an exact rational spectral certificate.
    data = {"alphabet": ["A", "B"], "P": [["1/2", "1/2"], ["1/4", "3/4"]],
            "U": [[1, 2], [1, -1]], "V": [["1/3", "2/3"], ["1/3", "-1/3"]],
            "eigenvalues": [1, "1/4"], "stationary": ["1/3", "2/3"],
            "gap_open_factor": "1/2", "gap_extend_factor": "3/4"}
    instance(data, ["AB", "BA"])
    report = {"status": "PASS", "arithmetic": "fractions.Fraction only", **COUNTS,
              "lean_compiled": False,
              "coverage": "Finite tests support the implementation; general claims use the paper and draft Lean proofs."}
    Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
