"""Synthetic checks and optional 100-taxon, 10,000-site timing run."""

import argparse
from itertools import product
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from site_fidelity import (  # noqa: E402
    change_resolution, compress_patterns, exact_em_step, fold_tree, gem_step,
    nni_profiles, objective, penalty_scale, posterior_matches, simulate,
)


def full_enumeration(tree, y, fidelity, q):
    probabilities = 0.0
    equality = np.zeros(len(tree.edges))
    for internal in product(range(q), repeat=len(tree.neighbors)-tree.tips):
        states = tuple(y) + internal
        matched = np.array([states[u] == states[v] for u, v in tree.edges])
        mass = np.prod(fidelity*matched + (1-fidelity)/q)/q
        probabilities += mass
        equality += mass*matched
    return np.log(probabilities), equality/probabilities


def check_small():
    rng = np.random.default_rng(834)
    q, sites, cap = 4, 19, 0.99
    tree = fold_tree(5)
    z = rng.uniform(0.24,0.81,(len(tree.edges),sites))
    obs = simulate(tree, q, z, rng)
    weights = rng.integers(1,4,sites)
    gamma = penalty_scale(8.0, q, weights)

    logp, post = posterior_matches(tree, obs, z, q)
    direct = [full_enumeration(tree, obs[i], z[:,i], q) for i in range(sites)]
    assert np.allclose(logp, [item[0] for item in direct], atol=1e-12)
    assert np.allclose(post, np.column_stack([item[1] for item in direct]), atol=1e-12)

    # Analytic derivatives checked against the original penalized observed likelihood.
    wmean = (z * weights).sum(axis=1)[:,None]/weights.sum()
    gradient = weights*((q-1)*post/(1+(q-1)*z)-(1-post)/(1-z)-2*gamma*(z-wmean))
    for e, i in [(0,0),(1,4),(4,sites-1)]:
        probe = np.zeros_like(z)
        probe[e,i] = 1e-5
        finite_diff = (objective(tree,obs,z+probe,weights,q,gamma)
                       - objective(tree,obs,z-probe,weights,q,gamma))/(2e-5)
        assert abs(finite_diff-gradient[e,i]) < 1e-7

    baseline = objective(tree,obs,z,weights,q,gamma,block=7)
    gem, score = gem_step(tree,obs,z,weights,q,gamma,cap,block=7)
    exact = exact_em_step(post,weights,q,gamma,cap)
    assert abs(score-baseline) < 1e-10
    assert objective(tree,obs,gem,weights,q,gamma) > baseline
    assert objective(tree,obs,exact,weights,q,gamma) > baseline
    assert objective(tree,obs,z,weights,q,gamma) == objective(tree,obs,z,weights,q,gamma,block=sites)
    a, b = 0.02, 0.05
    smoothed = objective(tree,obs,a+(1-a-b)*z,weights,q,gamma)
    assert smoothed >= baseline + weights.sum()*len(tree.edges)*np.log1p(-a-b)
    print("PASS: E-step enumeration, derivatives, monotone EM and the cutoff bound")

    internal, centers, innovations, gaps = nni_profiles(tree,obs,z,weights,q,gamma,cap,block=5)
    for row, (e, _, _) in enumerate(internal):
        for alternative in range(3):
            candidate, fidelities = change_resolution(tree,z,e,alternative,centers[row,alternative])
            actual = objective(candidate,obs,fidelities,weights,q,gamma) - baseline
            assert abs(actual-innovations[row,alternative]) < 1e-10
            assert gaps[row,alternative] < 1e-6
    print("PASS: all central NNI profiles match full scorings, dual gaps below 1e-6")

    repeated_raw = np.vstack((obs, (obs+1)%q))
    repeated_weights = np.ones(len(repeated_raw),dtype=int)
    repeated_z = np.tile(z, (1,2))
    compact, counts = compress_patterns(repeated_raw, q)
    shared_z = np.full((len(tree.edges),len(compact)),0.45)
    assert len(compact) < len(repeated_raw)
    repeated_z[:] = 0.45
    raw = objective(tree,repeated_raw,repeated_z,repeated_weights,q,gamma)
    compacted = objective(tree,compact,shared_z,counts,q,gamma)
    assert abs(raw-compacted) < 1e-10
    print("PASS: multiplicity-preserving alphabet/pattern compression")


def check_improving_topology():
    q, k, cap = 4, 4000, 0.99
    rng = np.random.default_rng(749)
    truth = fold_tree(4)
    center = next(e for e,(u,v) in enumerate(truth.edges) if min(u,v) >= 4)
    z = np.full((len(truth.edges),k),0.92)
    z[center] = 0.42
    obs = simulate(truth,q,z,rng)
    wrong, x = change_resolution(truth,z,center,1,z[center])
    weights = np.ones(k,dtype=int)
    gamma = penalty_scale(k*20, q, weights)
    internal, centers, deltas, gaps = nni_profiles(wrong,obs,x,weights,q,gamma,cap)
    move = int(np.argmax(deltas[0,1:]))+1
    assert deltas[0,move] > max(0,deltas[0,0]+gaps[0,0])
    improved, updated = change_resolution(wrong,x,internal[0][0],move,centers[0,move])
    truth_pair = {v for v in truth.neighbors[truth.edges[center][0]] if v < 4}
    new_edge = improved.edges[internal[0][0]]
    got_pair = {v for v in improved.neighbors[new_edge[0]] if v < 4}
    assert got_pair in (truth_pair,set(range(4))-truth_pair)
    assert objective(improved,obs,updated,weights,q,gamma) > objective(wrong,obs,x,weights,q,gamma)
    print("PASS: profiled NNI corrects a deliberately wrong synthetic quartet")


def benchmark():
    q, tips, sites, cap = 4, 100, 10_000, 0.999
    rng = np.random.default_rng(2014)
    tree = fold_tree(tips)
    generating = rng.uniform(0.6,0.91,(len(tree.edges),sites))
    observations = simulate(tree, q, generating, rng)
    distinct = len(compress_patterns(observations,q)[0])
    weights = np.ones(sites,dtype=int)
    z = np.full_like(generating,0.75)
    gamma = penalty_scale(float(sites)*7, q, weights)
    del generating
    start = perf_counter()
    history = []
    for _ in range(6):
        z, old = gem_step(tree,observations,z,weights,q,gamma,cap,rounds=18)
        history.append(old)
    end = objective(tree,observations,z,weights,q,gamma)
    history.append(end)
    elapsed = perf_counter()-start
    assert all(a <= b+1e-8 for a,b in zip(history,history[1:]))
    assert history[-1] > history[0]
    print(f"BENCHMARK: {tips} taxa, {sites} sites, {distinct} distinct equality patterns, {z.size} fidelity parameters")
    print(f"BENCHMARK: NumPy {np.__version__}, Python {platform.python_version()}, {platform.machine()}")
    print(f"BENCHMARK: six GEM steps and final score in {elapsed:.3f} s, peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")
    print("BENCHMARK: scores", " ".join(f"{s:.6f}" for s in history))

    start = perf_counter()
    internal, centers, improvements, gaps = nni_profiles(tree,observations,z,weights,q,gamma,cap)
    elapsed = perf_counter()-start
    top = np.unravel_index(np.argmax(improvements[:,1:]), improvements[:,1:].shape)
    candidate, values = change_resolution(tree,z,internal[top[0]][0],top[1]+1,centers[top[0],top[1]+1])
    actual = objective(candidate,observations,values,weights,q,gamma)-history[-1]
    assert abs(actual-improvements[top[0],top[1]+1]) < 2e-8
    print(f"BENCHMARK: {2*len(internal)} alternative NNI center profiles in {elapsed:.3f} s, maximum profile gap {gaps.max():.3g}")
    print(f"BENCHMARK: best conditional topological score change {actual:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--benchmark",action="store_true")
    args = parser.parse_args()
    check_small()
    check_improving_topology()
    if args.benchmark:
        benchmark()
