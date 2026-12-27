# More replacement categories and a free site-rate distribution

Le, Lartillot and Gascuel's Eq. (3.5) uses \(J\) reversible
replacement matrices \(Q_j\), their weights \(a_j\), and one shared
discrete-gamma rate distribution. For each site pattern \(x\) on
tree \(T\), the likelihood has the form

\[
L(x\mid T)=\sum_{j=1}^{J}\sum_{c=1}^{C}
a_j v_c L(x\mid T,r_c Q_j).
\]

In the original model \(v_c=1/C\), and the gamma shape fixes the
mean-one rates \(r_c\). The \(Q_j\) may include different overall
rates, equilibrium profiles and exchangeabilities. Section 7 asks
for more classes or nonparametric site rates. [Original article, §3(c) and §7](https://doi.org/10.1098/rstb.2008.0180)

Le and Gascuel crossed binary solvent exposure and three secondary
structure states in EX_EHO, yielding six empirically estimated
matrices. Their MIX version preserves the sum over matrix classes
on each site and uses a shared four-category discrete gamma. Figure 1
reports the aggregate AIC comparison on 300 HSSP test alignments
of their multi-matrix models including EX_EHO. [Le and Gascuel, 2010, Eq. (4) and Fig. 1](https://doi.org/10.1093/sysbio/syq002)

The free-rate distribution fits \(r_c\) and \(v_c\) on each alignment
subject to \(\sum_c v_c=1\) and \(\sum_c v_c r_c=1\). This retains the
product weights \(a_jv_c\) and the likelihood above. ModelFinder
describes fitting the weights and rates and comparing category
counts. In IQ-TREE, `EX_EHO+R4` uses this form with 24 terms and
`UL3+R4` uses it with 12. LG4X is a published four-category model
with a fixed pairing between matrices and freely fitted rates. It
uses four terms. [Le, Dang and Gascuel, 2012](https://doi.org/10.1093/molbev/mss112) · [ModelFinder, p. 587 and Online Methods](https://doi.org/10.1038/nmeth.4285) · [IQ-TREE 2.3.6 model definitions](https://github.com/iqtree/iqtree2/blob/v2.3.6/model/modelmixture.cpp)

Harada and colleagues' preprint combines 59 selected profiles, 28
exchangeability matrices and discrete gamma rates. This provides an
additional example of the refinements enabled by larger matrix
classes. [Harada et al., 2026 preprint, Table 2](https://doi.org/10.64898/2026.06.18.729217)

## Reproduce the released implementation check

The fixture has six synthetic tips and 200 sites. Use the Linux Intel
IQ-TREE 2.3.6 binary, whose release archive SHA-256 is
`47389ea3b32c5fb61fba1a2b65c0ea057467d71f39a51fc4c4624927f200786d`.
From this directory run the commands below. The topology is supplied.
The program fits branch lengths, and refits matrix weights and rate
parameters where the model permits.

```sh
for model in EX_EHO+G4 EX_EHO+R4 UL3+R4 LG4X; do
    iqtree2 -s input.fasta -te tree.nwk -m "$model" -nt 1 -wslmr --prefix "$model" --seed 3975
done
python3 verify.py
```

| Model | Terms per site | Fitted log likelihood |
| --- | ---: | ---: |
| EX_EHO+G4 | 24 | −1970.8581 |
| EX_EHO+R4 | 24 | −1969.2944 |
| UL3+R4 | 12 | −1985.0715 |
| LG4X | 4 | −1957.4031 |

The checker recombines all reported weighted component terms by
log-sum-exp. It agrees with 800 individual reported site
likelihoods within the rounding error, and the site totals match
the reported tree log likelihoods. Three EX_EHO mixture weights
are close to zero on this fixture. The reported scores characterize
these local training fits. [IQ-TREE release](https://github.com/iqtree/iqtree2/releases/tag/v2.3.6)
