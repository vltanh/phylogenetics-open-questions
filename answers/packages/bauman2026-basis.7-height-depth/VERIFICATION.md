# Verification

Run `python -B checks/verify.py` and compare the output with [results.json](checks/results.json). The verifier directly enumerates weighted forward leaf splits. It checks the height law, named joint covariance, selected basis coordinates, and exact-height moments for a mixed rational affine toll. It also checks the harmonic \(B_2\) mean, the published depth-variance mean, and the profile and affine witnesses.

Use `sha256sum -c palomar-source.sha256` to check the [archive](palomar-source.zip). Run `python -B checks/build_archive.py` to reproduce it. The metadata uses the checked-in Palomar v0.4 schema. [Metadata](lean/palomar/HeightDepth/formalization.yaml) · [Schema](checks/palomar-v0.4.schema.json)

From the extracted `lean/` directory, run `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The Challenge and Solution declarations are paired by [Comparator](lean/palomar/HeightDepth/comparator.json). The [verified module](lean/HeightDepth/Verified.lean) establishes the \(B_1\) and \(B_2\) coordinate formulas, the quadratic variance, both affine obstructions, both profile witnesses and the finite height-cutoff identity for ordered root splits. The manuscript proves the forward-process interpretation, full moment recurrence and arithmetic and storage bounds.
