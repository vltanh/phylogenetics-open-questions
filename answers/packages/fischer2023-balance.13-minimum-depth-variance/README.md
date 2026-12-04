# Counting trees of minimum leaf-depth variance

The binary minimum on each interval between powers of two is given by an affine formula in the leaf count. The active types identify every minimizing depth profile, and the unordered-root recurrence counts the shapes that realize each one. At 184 leaves the unique minimizing profile has one leaf at depth 2, nine at depth 7 and 174 at depth 8. It has variance 8055/33856 and 26,463 unlabelled binary shapes.

At powers of two the perfect binary tree is the unique minimizer. In the arbitrary-degree case the minimizing trees have equal leaf depths, and their count is Franklin Adams-Watters' [OEIS A120803](https://oeis.org/A120803). At each fixed deficit below a power of two the binary count is eventually a rational polynomial in the height.

- [Manuscript](docs/paper.pdf)
- [Lean theorem targets](lean/palomar/DepthMin/comparator.json)
- [Standalone package](submission.zip)

Lean, NanoDa and verified Con-Ron accepted 20 scoped theorem statements. They cover the literal Kraft and variance identities, the perfect-tree case, the affine interval and tie rules, the unordered daughter-pair counts, and both finite evaluations at 184 leaves. The manuscript connects the formulas to the published structural theorem, gives the arbitrary-degree recurrence and proves eventual polynomiality using the cited stabilization result.

Run the binary calculation and count the shapes in each minimizing profile.

```sh
python3 algorithm/extrema.py 184 --count
```

Run the Lean build from the standalone package.

```sh
sha256sum -c MANIFEST.sha256
cd lean
lake build
```
