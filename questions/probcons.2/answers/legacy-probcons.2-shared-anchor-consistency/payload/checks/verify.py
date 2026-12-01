#!/usr/bin/env python3
"""Independent exact checks; dense arrays occur only in this verifier."""
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json
from anchor_consistency import (Matrix, PairHMM, PosteriorOracle, ImplicitConsistency,
                                matrix_sum, progressive, render)

COUNTS = {}
def check(condition, category):
    assert condition, category
    COUNTS[category] = COUNTS.get(category, 0)+1


def brute_posteriors(x, y):
    """Enumerate literal positive-weight HMM paths, independently of forward/backward."""
    h = PairHMM()
    paths = []
    if not x and not y:
        paths.append((Q(1, 10), ()))
    def visit(i, j, previous, mass, matches):
        if (i, j) == (len(x), len(y)) and previous is not None:
            paths.append((mass*h.terminal[previous], matches))
            return
        for state, (di, dj) in enumerate(h.consume):
            a, b = i+di, j+dj
            if a > len(x) or b > len(y):
                continue
            transition = h.initial[state] if previous is None else h.transition[previous][state]
            if transition:
                emission = h.emission(state, x, y, a, b)
                visit(a, b, state, mass*transition*emission,
                      matches+((a-1, b-1),) if state == 0 else matches)
    visit(0, 0, None, Q(1), ())
    normalizer = sum((w for w, _ in paths), Q(0))
    assert normalizer > 0
    return Matrix.make(len(x), len(y), lambda i, j:
                       sum((w for w, pairs in paths if (i, j) in pairs), Q(0))/normalizer)


def dense_source(sequences):
    o = PosteriorOracle(sequences)
    return [[o.get(i,j) for j in range(len(sequences))] for i in range(len(sequences))]


def dense_transform(P, anchors=None):
    n = len(P)
    anchors = list(range(n)) if anchors is None else anchors
    return [[Matrix.eye(P[i][i].rows) if i == j else
             matrix_sum((P[i][z]@P[z][j] for z in anchors), P[i][i].rows, P[j][j].rows).scale(Q(1, len(anchors)))
             for j in range(n)] for i in range(n)]


def dense_rep(rep):
    return [[rep.block(i,j) for j in range(len(rep.U))] for i in range(len(rep.U))]


def valid_kernel(P):
    n = len(P)
    for i in range(n):
        check(P[i][i] == Matrix.eye(P[i][i].rows), "identity_self_blocks")
        for j in range(n):
            M = P[i][j]
            check(M == P[j][i].T, "symmetric_blocks")
            check(all(0 <= x <= 1 for row in M.data for x in row), "entry_probability_bounds")
            check(all(sum(row, Q(0)) <= 1 for row in M.data), "row_substochastic")
            check(all(sum((M[a,b] for a in range(M.rows)), Q(0)) <= 1 for b in range(M.cols)), "column_substochastic")


def max_error(P, QP):
    return max([Q(0)]+[abs(P[i][j][a,b]-QP[i][j][a,b]) for i in range(len(P))
                       for j in range(len(P)) for a in range(P[i][j].rows) for b in range(P[i][j].cols)])


def direct_SP(rep, columns):
    return sum((rep.block(i,j)[a,b] for col in columns for (i,a),(j,b) in combinations(col,2)), Q(0))


def all_matchings(n, m):
    out = set()
    def visit(i,j,pairs):
        if i == n and j == m:
            out.add(frozenset(pairs)); return
        if i < n: visit(i+1,j,pairs)
        if j < m: visit(i,j+1,pairs)
        if i < n and j < m: visit(i+1,j+1,pairs+[(i,j)])
    visit(0,0,[])
    return out


def main():
    h = PairHMM()
    check(sum(h.initial, Q(0))+Q(1,10) == 1, "proper_HMM_initial")
    for row, term in zip(h.transition, h.terminal):
        check(sum(row, Q(0))+term == 1, "proper_HMM_transitions")
    words = ["", "A", "B", "AA", "AB", "BA", "BB", "ABA"]
    for x,y in product(words, repeat=2):
        P = h.posterior(x,y)
        check(P == brute_posteriors(x,y), "literal_HMM_path_marginals")
        check(P == h.posterior(y,x).T, "HMM_transpose_symmetry")
        check(all(sum(row, Q(0)) <= 1 for row in P.data), "HMM_gap_deficits")
    datasets = [[""], ["A"], ["", "A", "AB"], ["A", "B", "AB"], ["AB", "BA", "AA", "B"]]
    for sequences in datasets:
        n = len(sequences)
        P = dense_source(sequences)
        valid_kernel(P)
        T1 = dense_transform(P)
        anchor_lists = [(i,) for i in range(n)] + list(product(range(n),repeat=2)) + [tuple(range(n))]
        for anchors in anchor_lists:
            oracle = PosteriorOracle(sequences)
            rep = ImplicitConsistency.from_anchors(oracle, anchors)
            sample = dense_transform(P, anchors)
            check(dense_rep(rep) == sample, "initial_feature_factorization")
            check(rep.width == sum(map(lambda z:len(sequences[z]), anchors)), "exact_anchor_residue_width")
            wanted = {tuple(sorted((i,z))) for i in range(n) for z in anchors if i != z}
            check(set(oracle.cache) == wanted, "only_anchor_incident_pair_calls")
            check(len(oracle.cache) <= n*len(anchors), "posterior_call_bound")
            calls = len(oracle.cache)
            initial_error = max_error(sample, T1)
            exact = T1
            for round_index in range(3):
                if round_index:
                    rep = rep.next_round()
                    sample = dense_transform(sample)
                    exact = dense_transform(exact)
                check(dense_rep(rep) == sample, "exact_compact_round_recurrence")
                valid_kernel(sample)
                check(max_error(sample,exact) <= 2**round_index*initial_error, "length_independent_round_error")
                check(rep.width == 2**round_index*sum(len(sequences[z]) for z in anchors), "doubled_feature_width")
                if tuple(anchors) == tuple(range(n)):
                    check(sample == exact, "all_anchors_exact_fallback")
            columns, tree = progressive(rep, oracle.lengths)
            check(len(oracle.cache) == calls, "no_later_posterior_calls")
            check([s.replace("-", "") for s in render(columns,sequences)] == sequences, "progressive_input_preservation")
            check(all(len({i for i,_ in col}) == len(col) for col in columns), "valid_alignment_columns")
            check(rep.alignment_score(columns) == direct_SP(rep, columns), "aggregated_full_SP_score")
            for i,j in combinations(range(n),2):
                left = [(i,a) for a in range(len(sequences[i]))]
                right = [(j,b) for b in range(len(sequences[j]))]
                check(rep.cross_column_score(left,right) ==
                      sum((rep.block(i,j)[a,b] for _,a in left for _,b in right),Q(0)), "profile_bilinear_identity")
    # Exact source and approximate-score candidate optimization, including ties.
    seqs = ["AB", "BA", "AA"]
    P = dense_transform(dense_source(seqs))
    o = PosteriorOracle(seqs)
    rep = ImplicitConsistency.from_anchors(o,[0])
    QP = dense_rep(rep)
    eta = max_error(P,QP)
    candidates = all_matchings(2,2)
    scores = {A:sum((P[0][1][a,b] for a,b in A),Q(0)) for A in candidates}
    approximate = {A:sum((QP[0][1][a,b] for a,b in A),Q(0)) for A in candidates}
    E = 2*eta
    for A in candidates:
        check(abs(scores[A]-approximate[A]) <= len(A)*eta, "alignment_pair_count_error")
    approx_max, true_max = max(approximate.values()), max(scores.values())
    safe = {A for A in candidates if approx_max-approximate[A] <= 2*E}
    true_best = {A for A in candidates if scores[A] == true_max}
    check(true_best <= safe, "all_true_ties_retained")
    check(all(true_max-scores[A] <= 4*E for A in safe), "safe_candidate_regret")
    check(all(true_max-scores[A] <= 2*E for A in candidates if approximate[A] == approx_max), "optimizer_regret")
    # A separated tie example verifies the whole-set equality rather than a single winner.
    true, approx = [Q(10),Q(10),Q(0)], [Q(19,2),Q(21,2),Q(1,2)]
    E = Q(1,2)
    check({i for i in range(3) if max(approx)-approx[i] <= 2*E} == {0,1}, "separated_optimal_tie_set")
    # Explicit black-box lower-bound completions; each scalar is a one-letter posterior.
    for n in range(2,9):
        I = [[Matrix.make(1,1,lambda a,b:int(i == j)) for j in range(n)] for i in range(n)]
        for t in [Q(1,7),Q(1)]:
            E = [[Matrix.make(1,1,lambda a,b:int(i == j) if i == j else t if {i,j} == {0,1} else 0)
                  for j in range(n)] for i in range(n)]
            check(dense_transform(E)[0][1][0,0] == 2*t/n, "unqueried_single_edge_effect")
            check(all(E[i][j] == I[i][j] for i in range(n) for j in range(n) if {i,j} != {0,1}), "missing_pair_indistinguishability")
        for m in range(2,n+1):
            B = set(range(n-m,n))
            C = [[Matrix.make(1,1,lambda a,b:int(i == j or i in B and j in B)) for j in range(n)] for i in range(n)]
            check(dense_transform(C)[n-2][n-1][0,0] == Q(m,n), "unqueried_clique_separation")
            check(all(C[i][j] == I[i][j] for i in range(n) for j in range(n) if i not in B or j not in B), "anchor_star_indistinguishability")
    example_sequences = ["ABA", "AAB", "BA", "ABB", "BAB", "AA"]
    oracle = PosteriorOracle(example_sequences)
    rep = ImplicitConsistency.from_anchors(oracle,[0,3]).next_round()
    columns,tree = progressive(rep,oracle.lengths)
    report = {"arithmetic":"exact fractions.Fraction", "checks":COUNTS,
              "total_checks":sum(COUNTS.values()), "status":"passed", "lean_compiled":False,
              "verification_only_dense_arrays":True,
              "example":{"posterior_calls":len(oracle.cache),"all_pairs_calls":15,
                         "rounds":2,"feature_width":rep.width,"alignment":render(columns,example_sequences),
                         "guide_tree":tree,"SP_score":str(rep.alignment_score(columns))}}
    Path(__file__).with_name("verification.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__ == "__main__": main()
