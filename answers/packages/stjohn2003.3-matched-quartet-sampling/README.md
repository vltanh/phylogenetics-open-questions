# Matched sampling for local JC69 quartets

An exact sampler reproduces the four-taxon marginal from a larger uniform binary JC69 tree. Its edge-count law gives an exponential-in-square-root site requirement for fixed average local accuracy above chance. The controlled 500-site experiment reproduces the trend toward a corrected four-point advantage at the higher evolutionary rate as source taxon count grows.

The [manuscript](docs/paper.pdf) includes the proof, original-source correction, experimental design and measured gaps. The [TeX source](docs/paper.tex) gives further details and citations. See the three reports under docs/ for the main experiment, eight-start sensitivity and total-length control.

Python experiment dependencies are pinned in requirements.txt. From this directory, the commands below reproduce the checks and reports.

    OPENBLAS_NUM_THREADS=1 python checks/verify.py
    OPENBLAS_NUM_THREADS=1 python code/experiment.py --workers 4
    OPENBLAS_NUM_THREADS=1 python code/experiment.py --workers 4 --short --starts 8
    OPENBLAS_NUM_THREADS=1 python code/experiment.py --workers 4 --length-control --starts 8

The standalone Palomar package is submission.zip. The Lean sources and pins are under lean/ in the repository and at the archive root in the standalone package. Eight proof obligations remain in QuartetSampling/Main.lean, with corresponding challenge declarations. The branch-length probability statements are drafted for finite support, which includes the benchmark law. Lean and Comparator execution were deferred.

Katherine St. John, Tandy Warnow, Bernard M. E. Moret and Lisa Vawter posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the argument, experiment, and draft formalization.
