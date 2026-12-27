# Reproducing the rooting comparisons

Run from the package directory in an isolated CPython 3.14 environment. The experiments use QR-STAR 1.3.0 with linear encoding, STAR scoring, abratio zero, coefficient 0.01 and seed 1234 plus the replicate index. The settings other than the seed follow [Appendix C.2](https://doi.org/10.1089/cmb.2023.0185). The reference and proposed methods receive the same unrooted species tree and estimated gene trees. The nearest-contrast votes use fitted lengths without a supplied noise threshold. Each output row records missed proper nontrivial clades. Zero means exact success. Dividing by the number of taxa minus two gives nCD.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/verify.py
python3 -B checks/summarize.py
python3 -B rooting.py checks/species.tre checks/genes.tre
```

## Controlled simulation

The [simulator](../checks/benchmark.py) uses a random species tree on eight taxa, a uniform root edge, independent population rates and additive locus effects. Each cell uses 200 replicates. Each replicate contains 32 independent loci, with 500 or 5000 sites per locus. Population intervals have minimum width $L$ in coalescent units. A population with $c$ gene lineages draws exponential waits with parameter $c(c-1)/2$ and merges a uniform pair. On an edge of length $d$, a site changes with probability $3(1-\exp(-4d/3))/4$ to a uniformly chosen different nucleotide.

QR-STAR uses the unrooted gene topologies inferred by neighbor joining. The metric methods parse the same Newick files and use the corresponding estimated path lengths. Zero-length branches keep their resolutions in the topology inputs. The [trial data](../checks/paired.csv) are paired across methods. The [summary script](../checks/summarize.py) computes the two-sided exact binomial tail on discordant paired successes.

```sh
export PYTHONHASHSEED=0 OPENBLAS_NUM_THREADS=1
python3 -B checks/benchmark.py --jobs 4 > simulation.csv
cmp checks/paired.csv simulation.csv
```

## External data

Use the [S201 simulation archive](https://gitlab.com/esayyari/ASTRALIII) from the ASTRAL-III study. The [external script](../checks/external.py) checks the archive SHA-256 digest, reads selected files in memory and evaluates the first 50 estimated genes of each replicate. It uses the uncontracted `estimatedgenetre` entries. The 201 taxa include the planted outgroup. The script shuffles their labels with a replicate-specific seed and orders the branches canonically after suppressing the root. The model tree is used to measure loss and to supply its unrooted topology. Its lengths and the original outgroup label do not enter the calls. See the [external trial records](../checks/s201.csv).

```sh
export PYTHONHASHSEED=0 OPENBLAS_NUM_THREADS=1
curl -fL 'https://gitlab.com/api/v4/projects/esayyari%2FASTRALIII/repository/blobs/b710a360004af86255d046f0d250c50ab5d16f62/raw' --no-clobber -o s201.tar.gz
python3 -B checks/external.py s201.tar.gz 4 > external.csv
cmp checks/s201.csv external.csv
```

## Candidate roots

The reference release filters the null edge and drops the first remaining candidate in `precompute_rooting_candidate_masks`. A trifurcating serialization can therefore lose a possible root. Both experiments serialize the supplied topology with a degree-two node on a fixed pendant edge independent of the truth. The duplicate presentation of that edge allows all roots to be scored. The scripts assert the reported search-space size and interpret a repeated Newick terminator as a single terminator. Root masks, induced quintet templates and output clades can be compared with direct restrictions of the input topology. The comparisons use the release scoring code without modifying its candidate scores.
