# Research checkpoint

## Selected result

`dress2012.4`, a 2012 fixed-tree subset-lasso question. The chordal observation class has an exact local characterization, a tight `2n−3`-cord shelling certificate, and a quadratic dense algorithm. The all-size theorem is the main result, not a fixed-size computation.

## Proof and verification

Simplicial deletion gives a triangle at the deleted parent. Strong compatibility of tree branch partitions places a replacement neighbor in the correct branch at each surviving interior, so coverage survives. Repeated deletion gives support triangles. Taking only two new cords at each reverse insertion yields a tight shellable set; its pivot cord need not already be selected, because the previous shelling has filled every old pair.

The independent program checked all graph inputs through six labels, all tree shapes in that range, 1,549 positive certificates, five larger quartet chains, and nine quartet blowups with explicit distinct positive weightings having the same observations. Lean source covers the new combinatorial and four-point arguments through an explicit branch interface; no compilation was requested or performed.

## Rejected or limited avenues

- `steel1992.5`: Habib–Stacho (2013) already prove coNP-completeness of quartet uniqueness; adjacent repository work covers special quartet parameters. No duplicate PR created.
- `bryant2006.1`: Baste–Paul–Sau–Scornavacca (2016), Theorems 1–2, give explicit `2^{O(k²)} n` algorithms. The qualitative practical/simplicity aspiration remains, but an existing algorithm is not repackaged as new.
- `bandelt1992.1`: excluded earlier because repository PR #12 already treats it.
- `warnow1994.3`: parked after source/algorithm audit; no sound improvement of the exact `n,k` dependence established.
- Requiring the extracted tight graph itself to be a triplet-cover 2-tree was not justified. The correct extraction is a shellable 2d-tree; the original chordal graph has the support triangles.
- General partial-distance existence and noisy fitting are separate problems. The reference input includes the fixed candidate tree.

## Remaining questions

An exact useful characterization for arbitrary nonchordal subset-induced cord graphs, especially unrestricted quartet families, remains open here. Nonbinary trees require additional branch conditions. Formalizing the ordinary graph-tree interpretation and refining the Python implementation into Lean would strengthen assurance; neither is hidden in the present claim.

Status of the original question: **Partial**. The new class theorem is **claimed**, pending peer review and optional Lean compilation.
