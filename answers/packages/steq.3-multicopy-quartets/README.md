# Quartet separation distances for multicopy gene trees

Draft answer to [steq.3](../../../questions/steq.3.json). Equations 1 and 2 of the [manuscript](docs/paper.pdf) give the exact STEQ separation and quartet support statistics when each represented species contributes one uniformly selected gene copy. The implementation averages these choices without sampling the copies. Modal quartet insertion gives a consistent species-tree topology under positive quartet coverage and a strict conditional modal gap. An exact positive-edge MSC example distinguishes the modal construction from raw pairwise averaging.

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Primary-source audit and scope](docs/RESEARCH.md)
- [Exact Python implementation](src/multicopy.py) and [synthetic checks](checks/verify.py)
- [Lean and Palomar source](lean/README.md) and [submission instructions](SUBMISSION.md)

Run the synthetic checks with Python 3.10 or later and its standard library.

```sh
python -B checks/verify.py
```

Software integration, empirical accuracy and inference of coalescent branch lengths are outside the draft's scope. Lean and Comparator compilation are deferred. Four proofs are unfinished.
