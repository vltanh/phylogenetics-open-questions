# NANUQ.2 — Frontier minimality and quadrangular split graphs

**Catalogue question: Partial. Scoped explicit counterexamples and fixed-boundary classifications: Claimed.**

This directory addresses the 2019 open question after Definition 29 and Proposition 30 of Allman–Baños–Rhodes, *NANUQ* (doi:10.1186/s13015-019-0159-2): is a frontier-minimal outer-labelled splits graph necessarily edge-minimal in the Circular Network Algorithm's class of graphs with parallelogram bounded faces, and how unique is it?

## Main result: a genuine level-1 five-taxon cycle

For components a,b,c,d,e in cyclic order, with a below the hybrid node, Lemma 32 of NANUQ gives the cycle splits
`A1=ab|cde`, `A2=abc|de`, `B2=bc|ade`, `B3=bcd|ae`. Add the five singleton splits.

The exact 13-edge frontier bound is attained by **two different split graphs**:
* **H_oct**: eight boundary core edges and five pendant taxon edges, **13 total edges**, one octagonal bounded face.
* **H_square**: the same edges plus diagonals `v1-v4` (A1) and `v4-v7` (B3), **15 total edges**, three bounded split-colour rhombi.

Every colour-cut has exactly two connected components with the specified taxon partition. The drawings are planar with no proper edge crossings. Thus the frontier and quadrangular edge-minimality notions are not equivalent **even for a genuine level-1 source split system**, using the connected-colour-cut definition of a splits graph stated in NANUQ.

For the fixed eight-corner boundary and simple split-coordinate quadrangular completions, Euler's formula gives a minimum of 15 total edges; exactly these two diagonals are legal, so **H_square is the unique edge-minimal quadrangular completion of that fixed boundary**.

The bare five-cycle octagon need not be globally cube-isometric on every pair of *unlabelled* interior vertices, an extra condition absent from the connected-cut definition. Its taxon-to-taxon distances equal the split metric, checked independently.

## A separate six-taxon uniqueness counterexample

Use the circular splits `A=bcd|aef`, `B=cde|abf`, `C=def|abc` plus six singleton splits. Three graphs share the **12-edge minimum frontier** and all nine colour-cuts: a bare 12-total-edge hexagon, and **two distinct minimum-edge 15-total-edge three-rhombus fillings**, with complementary centres 010 and 101. Euler's formula plus cube bit adjacency proves these exhaust minimum quadrangular completions **of the fixed boundary**. This general circular split system is **not claimed to be level-1-derived**. The elementary three-rhombus flip is classical; we credit it.

## Full reproducibility package

The committed and SHA-verified `core_sources.tar.xz` contains the complete exact checkers and Lean/Palomar source project, including:
- [`docs/paper.md`](docs/paper.md): readable mathematical manuscript with full explicit counterexamples and arguments; the independently rendered six-page LaTeX/PDF manuscript is supplied in the separate complete-package download accompanying the research response;
- `checks/verify_five.py` and `checks/verify.py`: exact Python graph-cut, face, planarity and split-system audits;
- `lean/SplitHexagon/{Defs,Main}.lean`: **27 uncompiled proof-draft targets**, 11 five-taxon and 16 six-taxon;
- `lean/palomar/SplitHexagon/{Challenge,Solution}.lean`, Comparator JSON and official-form YAML v0.4;
- pinned Lean/Mathlib version, axiom-audit script, paper bibliography, and detailed submission instructions.

After cloning, run `python3 unpack_sources.py` in this question directory, then:
```sh
python3 checks/verify_five.py
python3 checks/verify.py
python3 checks/generate_palomar.py --check
python3 checks/check_package.py
```

The exact checks and static interfaces passed. **Lean was not compiled, kernel checked or submitted to Palomar; Comparator/NanoDa and human expert review remain pending.** The draft uses a cited general Euler lower bound and the published NANUQ frontier lower bound at the paper level, not as kernel-checked Lean theorems. The user-facing conversation also supplies the already-rendered complete manuscript PDF and a directly downloadable ZIP.

**Open boundary:** The universal equivalence and general uniqueness questions are answered negatively. A positive classification of all circular split systems with unique frontier-minimal or edge-minimal quadrangular realizations remains open; other definitions imposing global cube-isometric embeddings require separate analysis.

## Prior literature
Allman, Baños & Rhodes (2019), doi:10.1186/s13015-019-0159-2; Dress & Huson (2004), *Constructing splits graphs*, doi:10.1109/TCBB.2004.27. Hexagon-rhombus flips are classical and not claimed new.

**GitHub artifact format:** The 13-file Lean/checker archive is committed in XZ form with verified Git SHA `a75d876b4f383b6ac9bf0ea59fb29083c1545cba`. The extended manuscript is readable directly as `docs/paper.md`. The final rendered six-page PDF and its full LaTeX source are distributed in a separate downloadable complete-package ZIP, not falsely represented as included in the GitHub archive.
