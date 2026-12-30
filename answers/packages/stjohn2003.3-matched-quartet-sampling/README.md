# Matched sampling for local JC69 quartets

An exact sampler reproduces the four-taxon marginal from a larger uniform binary JC69 tree. Its edge-count law gives an exponential-in-square-root site requirement for fixed average local accuracy above chance. The controlled 500-site experiment reproduces the trend toward a corrected four-point advantage at the higher evolutionary rate as source taxon count grows.

The [manuscript](docs/paper.pdf) includes the proof, primary sources, experimental design and measured gaps. The [TeX source](docs/paper.tex) gives further details and citations. See the three reports under docs/ for the main experiment, eight-start sensitivity and total-length control.

Python experiment dependencies are pinned in requirements.txt. From this directory, the commands below reproduce the checks and reports.

    OPENBLAS_NUM_THREADS=1 python checks/verify.py
    OPENBLAS_NUM_THREADS=1 python code/experiment.py --workers 4
    OPENBLAS_NUM_THREADS=1 python code/experiment.py --workers 4 --short --starts 8
    OPENBLAS_NUM_THREADS=1 python code/experiment.py --workers 4 --length-control --starts 8

The standalone Palomar package is [submission.zip](submission.zip). Lean verifies the finite arm update, positive composition transition, total moments, JC69 composition and local pruning, and the pendant-product bound. The manuscript supplies the full tree restriction law and asymptotic arguments.

    (cd lean && lake build && lake env lean scripts/Audit.lean)
    sha256sum -c MANIFEST.sha256
