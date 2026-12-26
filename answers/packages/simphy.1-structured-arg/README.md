# Migration and intralocus recombination on SimPhy locus trees

Question `simphy.1` asks whether the SimPhy gene stage can allow between-species migration and recombination within a locus. The companion consumes an original SimPhy locus-tree export and its daughter-bound file. It returns a carrier-event graph and a local genealogy for each modeled site. The proof gives the jointly conditioned law and recovers the original fixed-locus gene stage with migration and recombination set to zero and rates matched.

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean scope](docs/FORMALIZATION.md) · [Source audit](docs/SOURCE_AUDIT.md) · [Palomar source archive](submission/palomar-submission.tar.gz)

## Run the synthetic example

```sh
python3 structured_arg.py examples/demography.json --seed 28
```

To recreate the schedule from the included native export, set migration contacts between its named homologous populations:

```sh
python3 simphy_schedule.py examples/native-locus.trees examples/native-daughters.out \
  --sites 5 --individuals 2 --pair-rate 0.3333333333333333 --recombination 0.015 \
  --contact A_0 B_0 0 6 0.03 --contact B_0 A_0 0 6 0.03
```

The converter accepts SimPhy's labeled plain Newick and bounded-daughter output from `-OL 1 -ON 1 -OT 0` for positive dated edges and contemporaneous leaves. Its pair rate is the coalescence rate for one pair in calendar generations, and its crossover parameter is the rate per modeled link. Contacts are backward ancestry moves with a supplied range of calendar generations. A full JSON schedule can set a separate pair rate per population and a separate rate for each interval, link, and migration direction.

The attempt cap returns an explicit failure when all proposals miss the joint bounds. The implementation reports event times beyond floating-point resolution. Genome-wide production benchmarks and ordinary SimPhy release integration are outside this prototype. The package includes its own standard-library engine and no SimPhy binaries.

Run `python3 checks/verify.py` for acceptance probability comparisons and native-export graph audits. To repeat the zero-rate comparison against the pinned original release, pass its Linux executable and a scratch directory to `python3 checks/native_baseline.py`. That script runs the native command and verifies the exported fixture and root-age summaries. Run `python3 checks/package_submission.py` to rebuild the archive.

From `lean/`, run `lake build BoundedARG BoundedARG.Solution` and `lake env lean scripts/Audit.lean`. See the [credits](docs/CREDITS.md) for the question and package provenance.
