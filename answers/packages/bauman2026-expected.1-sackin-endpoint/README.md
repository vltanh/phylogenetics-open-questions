# Sackin asymptotics near the caterpillar limit

For fixed split laws, Broutin and Holmgren's split-tree theorem gives Sackin mean asymptotics via the external completion identity. The leading coefficient is the reciprocal of the expected entropy of the daughter fractions. The draft studies the varying-law regime. When the mean smaller fraction is asymptotic to $c/n$ and its second moment is $o(1/n)$, the Sackin index divided by $n^2$ converges in mean to $(c-\log(1+c))/c^2$, with value $1/2$ at $c=0$. Rare balanced splits can change this coefficient even at the same scaled mean.

The [paper](docs/paper.pdf) includes a finite-size bound. Run `python -B checks/verify.py` for the exact discrete-model checks and numerical checks of the deterministic approximation. Lean and Comparator execution are deferred.
