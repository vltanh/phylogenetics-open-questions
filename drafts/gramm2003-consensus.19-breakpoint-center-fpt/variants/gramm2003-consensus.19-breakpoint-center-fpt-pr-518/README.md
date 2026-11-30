# Breakpoint Center is FPT in the radius

**Status: Claimed (mathematical proof, unreviewed).** Catalogue question `gramm2003-consensus.19`, Gramm's 2003 dissertation, §7.5 question 3, printed p.135. This is the signed fixed-sentinel problem from §7.1, not merely an unsigned or two-input special case.

For arbitrary k input signed genomes on n genes, the decision/search problem with maximum breakpoint distance d has a deterministic exact (d+2)^{O(d)} poly(n,k)-time algorithm. The paper also proves this for unsigned linear genomes (unordered adjacencies) and notes the directed variant. In particular, the 2024 radius-only Breakpoint Closest question is addressed for the unsigned convention as well.

## Proof
A node fixes missing reference adjacencies D and novel adjacencies A. Choose a feasible completion closest to the reference. For any violated input, the additive counting identity forces every true center to realize one of at most 4d new edits. Branch on these edits; depth is at most 2d. To implement the oracle, enumerate the routes of at most d cuts of the reference. Mark all constrained ports, and keep only O((d+1)^2) candidate cut locations using rank-preserving gap compression. The unsigned case additionally preserves singleton blocks.

## Files
- [Draft paper (LaTeX)](docs/paper.tex): full theorem, proof, stronger unsigned result, source discussion.
- [Source audit](docs/SOURCES.md): prior work, repository screening, exact conventions.
- [Signed executable algorithm](checks/verify.js) and [unsigned extension](checks/unsigned.js): Node.js, no dependencies.
- `lean/BreakpointCenter/`: definitions and draft formal proofs of the counting, progress, search, and signed rank compression lemmas.
- `lean/palomar/BreakpointCenter/`: challenge, solution, comparator, formalization metadata. **Scaffold only, not yet ready for certified submission.** The draft is uncompiled. The signed routing correspondence, unsigned gap relocation, and time accounting are proved in the paper, not formalized in Lean; review and complete these bridges before submission.

## Validation
The implementation and tests were executed in JavaScript before pushing. Signed: 9,356 center decisions and 140 oracle comparisons. Unsigned: 2,464 center decisions and 220 oracle comparisons (including 60 longer-reference tests at radius 2). All passed. Exhaustive tests are finite checks, not proof of the general result.

```sh
node checks/verify.js
node checks/unsigned.js
cd docs && latexmk -pdf paper.tex
# Draft formalization (not run here):
cd ../lean
lake exe cache get
lake build
```

No human or Lean kernel has certified the work. Claimed refers to the complete paper argument; the Palomar scaffold is explicitly draft.
