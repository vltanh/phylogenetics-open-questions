"""Paired GTR+G4 benchmarks for gamma shape, branch lengths and unrooted topology."""
import argparse
from itertools import combinations

import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

from gamma_tripod import inverse, mixed_root, spectral_data
from infer import category_means, neighbor_joining, normalized_generator, similarities
from verify import EDGES, splits_from_newick
from verify_gamma_tripod import patterns

PI = np.array([.31, .19, .27, .23])
RATES = np.array([.7, 3., .5, .4, 2., 1.])
TRUE_SHAPE = .83
ARMS = np.array([.19, .62, 1.15])
SHAPE_BOUNDS = (.1, 8.)


def generator(pi, exchangeabilities):
    exchange = np.zeros((4, 4))
    for (i, j), rate in zip(combinations(range(4), 2), exchangeabilities):
        exchange[i, j] = exchange[j, i] = rate
    q = exchange*pi
    np.fill_diagonal(q, -q.sum(axis=1))
    return q


def pattern_probabilities(params, pi):
    """GTR pruning for all 64 patterns, with pi fixed to the pooled estimate."""
    values = np.exp(params)
    q = generator(pi, np.r_[values[:5], 1.])
    q /= -pi@q.diagonal()
    root = np.sqrt(pi)
    eig, basis = np.linalg.eigh(q*root[:, None]/root)
    times = values[5:8, None]*category_means(values[-1], 4)
    decay = np.exp(times[:, :, None]*eig)
    transition = ((basis*decay[:, :, None, :])@basis.T)*root/root[:, None]
    return np.einsum("s,rsa,rsb,rsc->abc", pi, *transition).ravel()/4


def likelihood_fit(frequencies, pi):
    """Minimize multinomial deviance using two starts independent of truth."""
    present = frequencies>0
    def residual(params):
        predicted = pattern_probabilities(params, pi)
        if np.min(predicted)<=0:
            raise FloatingPointError("nonpositive pattern probability")
        delta = predicted[present]/frequencies[present]-1.
        # x - log(1+x) loses precision near zero.
        small = abs(delta)<1e-4
        dev = np.empty_like(delta)
        dev[small] = delta[small]**2*(.5-delta[small]/3+delta[small]**2/4)
        dev[~small] = delta[~small]-np.log1p(delta[~small])
        result = np.sqrt(2*predicted)
        result[present] = np.sign(delta)*np.sqrt(2*frequencies[present]*dev)
        return result
    bounds = (np.log([.001]*5+[.001]*3+[SHAPE_BOUNDS[0]]),
              np.log([1000.]*5+[8.]*3+[SHAPE_BOUNDS[1]]))
    fits = []
    for start_shape in (.4, 2.):
        initial = np.log([1.]*5+[.4]*3+[start_shape])
        fit = least_squares(residual, initial, bounds=bounds, max_nfev=200,
                            xtol=2e-10, ftol=2e-10, gtol=2e-10)
        if fit.success and np.isfinite(fit.cost):
            fits.append(fit)
    if not fits:
        raise RuntimeError("likelihood optimization did not converge")
    best = min(fits, key=lambda fit: fit.cost)
    values = np.exp(best.x)
    return values[-1], values[5:8]


def distance_limbs(data, pi, sim, shape):
    if shape is None:
        def invert(values):
            return -np.log(values)
    else:
        def invert(values):
            return inverse(values, shape, 4, "mean", 0.)
    distances = invert(sim)
    _, scale = normalized_generator(data, pi, sim, shape, distances, "gtr", inverse_fn=invert)
    return np.maximum(0., distances.sum(axis=1)-distances.sum()/4)*scale


def compare(reps, site_counts=(500, 1000), historical=False):
    q = generator(PI, RATES)
    truth = ARMS*(-PI@q.diagonal())
    law = patterns(PI, q, ARMS, TRUE_SHAPE, 4, "mean", 0.).ravel()
    params = np.log(np.r_[RATES[:-1], truth, TRUE_SHAPE])
    np.testing.assert_allclose(pattern_probabilities(params, PI), law, atol=2e-13)
    a, limbs = likelihood_fit(law, PI)
    np.testing.assert_allclose(np.r_[a, limbs], np.r_[TRUE_SHAPE, truth], atol=1e-7)
    rng = np.random.default_rng(88653)
    patterns_by_tip = np.array(np.unravel_index(np.arange(64), (4, 4, 4)))
    for sites in site_counts:
        fits = {key: [] for key in ("mixed", "likelihood", "constant", "known_shape")}
        paired = []
        baseline_on_mixed = []
        for replicate in range(reps):
            if not historical:
                rng = np.random.default_rng([88653, sites, replicate])
            counts = rng.multinomial(sites, law)
            data = np.repeat(patterns_by_tip, counts, axis=1)
            if np.any(np.bincount(data.ravel(), minlength=4)==0):
                # All four fits use the same positive empirical base frequencies.
                continue
            sim, pi, _ = similarities(data, 4, "gtr")
            _, _, basis = spectral_data(data, pi, 3)
            estimates = {}
            try:
                shape, _ = mixed_root(data, pi, basis, SHAPE_BOUNDS, 4, "mean", 0.)
                estimates["mixed"] = shape, distance_limbs(data, pi, sim, shape)
            except ValueError:
                pass
            try:
                estimates["likelihood"] = likelihood_fit(counts/sites, pi)
            except (RuntimeError, FloatingPointError):
                pass
            for key, a in (("constant", None), ("known_shape", TRUE_SHAPE)):
                estimates[key] = np.nan, distance_limbs(data, pi, sim, a)
            for key, (a, lens) in estimates.items():
                fits[key].append((abs(a-TRUE_SHAPE), np.mean(abs(lens-truth))))
            if "mixed" in estimates:
                baseline_on_mixed.append(fits["constant"][-1][1])
            if "mixed" in estimates and "likelihood" in estimates:
                paired.append(np.array(fits["mixed"][-1])<fits["likelihood"][-1])
        for key, errors in fits.items():
            med = np.median(errors, axis=0) if errors else [np.nan, np.nan]
            print(sites, key, len(errors), "of", reps, "median absolute shape error", f"{med[0]:.6f}",
                  "median mean absolute limb error", f"{med[1]:.6f}",
                  "90th percentile limb error",
                  f"{np.quantile(np.asarray(errors)[:, 1], .9):.6f}" if errors else "NA", flush=True)
        if baseline_on_mixed:
            mixed_errors = np.asarray(fits["mixed"])[:, 1]
            print("constant/mixed median branch errors on the same fits",
                  np.median(baseline_on_mixed), np.median(mixed_errors),
                  "mixed lower", np.sum(mixed_errors<baseline_on_mixed), "of", len(mixed_errors))
        print("mixed beats likelihood on shape and limbs respectively", np.sum(paired, axis=0),
              "in", len(paired), "paired fits", flush=True)


def topology_comparison(reps, site_counts=(500, 1000), historical=False):
    q = generator(PI, RATES)
    q /= -PI@q.diagonal()
    rates = category_means(TRUE_SHAPE, 4)
    pendant = [.06, 1.60, .20, 1.80, .068, 1.90, .08]
    short = [(u, v, pendant[v] if v<7 else .08*(1+.1*(v-9))) for u, v, _ in EDGES]
    truth = {(0, 1), (0, 1, 2), (4, 5, 6), (5, 6)}
    names = list(map(str, range(7)))

    def recovered_splits(distances):
        estimated = splits_from_newick(neighbor_joining(distances, names)[0])
        return len(estimated & truth)

    for design, edges in (("ordinary", EDGES), ("short_internals", short)):
        transitions = [np.cumsum([expm(q*t*r) for r in rates], axis=-1) for _, _, t in edges]
        for sites in site_counts:
            methods = ["constant", "mixed_3", "mixed_7", "known_shape"]
            by_method = {key: [] for key in methods}
            failures = dict.fromkeys(methods, 0)
            for seed in range(reps):
                rng = np.random.default_rng(71637+seed if historical else [71637, sites, seed])
                bins = rng.integers(0, 4, sites)
                states = {7: rng.choice(4, sites, p=PI)}
                for (parent, child, _), cumulative in zip(edges, transitions):
                    cutoffs = cumulative[bins, states[parent], :3]
                    states[child] = (rng.random((sites, 1))>cutoffs).sum(axis=1)
                data = np.stack([states[k] for k in range(7)])
                if np.any(np.bincount(data.ravel(), minlength=4)==0):
                    for key in methods:
                        failures[key] += 1
                        by_method[key].append(0)
                    continue
                sim, pi, _ = similarities(data, 4, "gtr")
                by_method["constant"].append(recovered_splits(-np.log(sim)))
                by_method["known_shape"].append(recovered_splits(inverse(sim, TRUE_SHAPE, 4, "mean", 0.)))
                for anchors in (3, 7):
                    key = f"mixed_{anchors}"
                    _, _, basis = spectral_data(data, pi, anchors)
                    try:
                        shape, _ = mixed_root(data[:anchors], pi, basis, SHAPE_BOUNDS, 4, "mean", 0.)
                    except ValueError:
                        failures[key] += 1
                        by_method[key].append(0)
                        continue
                    by_method[key].append(recovered_splits(inverse(sim, shape, 4, "mean", 0.)))
            recovered = {key: scores.count(len(truth)) for key, scores in by_method.items()}
            split_fractions = {key: round(float(np.mean(scores))/len(truth), 5) for key, scores in by_method.items()}
            print(design, sites, "exact topology counts", recovered, "out of", reps,
                  "fit failures", failures, "fraction of true splits returned", split_fractions, flush=True)
            # Matched counts expose comparisons hidden by marginal success rates.
            for key in ("mixed_3", "mixed_7"):
                exact = np.asarray(by_method[key])==len(truth)
                constant = np.asarray(by_method["constant"])==len(truth)
                print(key, "only mixed exact", np.sum(exact & ~constant),
                      "only constant exact", np.sum(~exact & constant), flush=True)


def method_figure(path):
    """Draw the exact single-contrast calibration example used in the paper."""
    import matplotlib.pyplot as plt
    color = "#135d76"
    plt.rcParams.update({"font.size": 10, "pdf.fonttype": 42})
    fig, (tree, curve) = plt.subplots(1, 2, figsize=(6.4, 2.05),
                                     gridspec_kw={"width_ratios": [1, 1.7]})
    fig.subplots_adjust(left=.02, right=.98, bottom=.25, top=.92, wspace=.26)
    # The arm labels give the mode lengths. The diagram is schematic.
    for (x, y), label, label_pos, length, length_pos in [
        ((-.8, .65), "Tip 1", (-1.02, .81), "0.2", (-.65, .19)),
        ((-.8, -.65), "Tip 2", (-1.02, -.86), "0.6", (-.62, -.47)),
        ((1.05, 0.), "Tip 3", (1.22, 0.), "1.1", (.53, .15))]:
        tree.plot([0, x], [0, y], color=color, lw=2, solid_capstyle="round")
        tree.scatter(x, y, color=color, s=15)
        tree.text(*label_pos, label, ha="center", va="center", fontsize=9)
        tree.text(*length_pos, length, ha="center", va="center")
    tree.scatter(0, 0, color=color, s=16)
    tree.set(xlim=(-1.4, 1.57), ylim=(-1.05, 1.05), aspect="equal")
    tree.set_axis_off()
    exposure = np.array([.8, 1.3, 1.7, 1.9])
    observed = np.exp(-exposure[:, None]*category_means(.8, 4)).mean(axis=1)
    trial = np.linspace(.25, 1.8, 100)
    corrected = np.array([inverse(observed, a, 4, "mean", 0.) for a in trial])
    ratio = corrected[:, :3].sum(axis=1)/corrected[:, 3]
    curve.plot(trial, ratio, color=color, lw=2.1)
    curve.axhline(2., color=".45", lw=.9, ls="--")
    curve.vlines(.8, 1.48, 2., color=".45", lw=.9, ls=":")
    curve.scatter([.8], [2.], color=color, s=22, zorder=3)
    curve.annotate("Recovered shape 0.8", xy=(.8, 2.), xytext=(.84, 1.78), fontsize=9)
    curve.set(xlim=(.25, 1.8), ylim=(1.48, 2.23), xticks=[.4, .8, 1.2, 1.6],
              yticks=[1.6, 1.8, 2, 2.2], xlabel="Trial gamma shape", ylabel="Corrected ratio")
    curve.spines[["top", "right"]].set_visible(False)
    fig.savefig(path, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, help="default 100 on short alignments or 30 in the historical long-sequence benchmark")
    parser.add_argument("--long", action="store_true", help="reproduce the earlier long-sequence designs and random streams")
    parser.add_argument("--sites", nargs="+", type=int, help="override the default 500 and 1000 sites")
    parser.add_argument("--experiment", choices=["tripod", "topology", "both", "figure"], default="both")
    args = parser.parse_args()
    if args.long and args.sites:
        parser.error("use either --long or --sites")
    if args.sites and min(args.sites)<1:
        parser.error("site counts must be positive")
    if args.replicates is None:
        args.replicates = 30 if args.long else 100
    if args.replicates<1:
        parser.error("replicates must be positive")
    if args.experiment=="figure":
        from pathlib import Path
        method_figure(Path(__file__).with_name("tripod-calibration.pdf"))
    if args.experiment in ("tripod", "both"):
        compare(args.replicates, (10000, 100000) if args.long else args.sites or (500, 1000), args.long)
    if args.experiment in ("topology", "both"):
        topology_comparison(args.replicates, (2000, 20000) if args.long else args.sites or (500, 1000), args.long)
