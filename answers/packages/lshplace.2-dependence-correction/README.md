# Dependence in ancestral placement scores

Partial result for [lshplace.2](../../../questions/lshplace.2.json).

This directory studies the dependence issue in the distance phase of [LSHPlace (Brown and Truszkowski, 2013, §3.4)](https://psb.stanford.edu/psb-online/proceedings/psb13/brown.pdf). It supplies an exact failure family for the published local score, then a calibrated replacement that identifies the correct interior edge on a known finite CFN tree. The replacement allows dependent ancestral features and has an abstaining version based on simultaneous correlation intervals.

See the [paper](docs/paper.pdf), [source](docs/paper.tex), [literature](AUDIT.md) and [paper and Lean correspondence](CLAIM_MAP.md).

## Results

The original score for edge `uv` is

$$
S(uv)=\{d(\widehat X_u,X_q)+d(\widehat X_v,X_q)-d(\widehat X_u,\widehat X_v)\}/2.
$$

**A strict obstruction for every reference size at least three.** Let an internal vertex `u` have two leaf neighbors `a,b`, and an arbitrary finite subtree at its third edge. With incident flip probabilities `pa,pb,pc` in `(0,1/2)`, the condition

$$
p_a(1-p_b)(1-p_c)<(1-p_a)p_bp_c
$$

forces the marginal maximum-likelihood call at `u` to copy leaf `a` for every observation in the entire reference tree. The condition is sharp for uniform strict dominance over all nonnegative nonzero likelihood messages. If a query attaches inside `ua`, at distance `t>0` from `a` and pendant length `p`, the true edge scores `p+t`, while the wrong neighbor `ub` scores `p`. This is a population failure. It occurs with all three incident flip probabilities below `1/8`.

**An exact replacement certificate on a known CFN tree.** For each oriented candidate edge, average the leaf and query correlations over anchors on that side with arbitrary nonnegative, nonzero weights. Divide that average by the same weighted backbone correlation from the edge endpoint, and apply `−log(·)/2`. Call the two calibrated distances `Du,Dv`, and let `L` be the candidate length. Then

$$
x=(D_u-D_v+L)/2
$$

is strictly inside `(0,L)` exactly when the query attaches inside that edge. On the true edge, `x` equals the attachment coordinate and `(Du+Dv−L)/2` equals the pendant length. On a false edge, `x≤0` or `x≥L`. This holds for every finite topology and every allowed choice of directional weights. No independence between the features is required. Vertex attachments may lead to abstention.

**A finite-data and computational route.** Simultaneous intervals for all directional correlations give conservative intervals for `x`. An interval wholly inside `(0,L)` certifies the edge. Nonpositive correlation lower bounds cause abstention. Under independent CFN sites, a standard Hoeffding bound and a union bound supply the intervals even though features share leaves and the query. Fixed positive leaf masses let two tree passes evaluate every edge in `O(|V|)` arithmetic operations after `O(nm)` direct leaf and query correlation computation for `n` leaves and `m` sites. The cost is for a complete scan.

## Formal scope

Lean compares marginal calls for arbitrary nonnegative nonzero messages and computes correlations of a finite CFN law. It classifies interior attachments from explicit path arrays with nonnegative overlaps and positive total weight on each side. The interval result is conditional on simultaneous enclosures. The tree reduction, Hoeffding coverage and numerical implementation are separate arguments.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

See the [verification details](VERIFICATION.md) and [local verification paths](SUBMISSION.md).

## Run the prototype

`checks/certify.py` reads JSON with a finite positive-length tree, one binary sequence per leaf, a binary query sequence of equal length, and an optional `delta` (default `0.05`). Optional leaf weights must be positive. It returns the unique accepted edge, or abstains. Save this example as `input.json`.

```json
{
  "edges": [["u", "a", 0.10], ["u", "b", 0.20], ["u", "c", 0.30]],
  "sequences": {"a": "0011", "b": "0110", "c": "1010"},
  "query": "0010",
  "delta": 0.05
}
```

```sh
python3 checks/certify.py input.json
python3 checks/verify.py
python3 lean/scripts/source_check.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/LSHDependence/comparator.json
```

The example abstains because the correlation intervals include zero. The program reads decimal input exactly, computes empirical correlations and weighted sums as fractions, and rounds the calibration and distance bounds outwards. The published endpoints use outward rounding to binary floating point. An edge qualifies only if its entire coordinate interval lies inside the edge.

The coverage statement requires independent sites, the true fixed CFN backbone and weights chosen independently of the evaluated sites. Estimated backbones, data-dependent weights, rate mixtures and candidate completeness in sublinear time remain open here.

Licensed under [Apache-2.0](LICENSE).
