# Palomar source package for rosenberg2002.5

The standalone archive contains the manuscript, executable checks, and Lean project. The pinned toolchain and dependency lockfile are under `lean/`. The Comparator configuration is at `lean/palomar/StructuredConcordance/comparator.json`. The Challenge contains the target statements and imports the shared definitions. The Solution imports the proofs.

From the extracted archive, run the executable checks with the pinned Python dependencies and build the Lean project from its own directory.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 python checks/verify.py
OPENBLAS_NUM_THREADS=1 python checks/check_monophyly.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
