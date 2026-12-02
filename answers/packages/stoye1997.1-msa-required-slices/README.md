# Zero-length slicing constraints in one run of MSA

[`stoye1997.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/stoye1997.1.json) proposes computing DCA slicing sites first and feeding them into one MSA run. This package extends the pinned NCBI MSA 2.1 source with a slicing-site input. The patched program minimizes the original quasi-natural score among alignments visiting every required prefix vector. It carries the previous column across the cut and uses original full-sequence coordinates for gap-end treatment. [Stoye et al., §5](https://doi.org/10.1016/S0893-9659(97)00013-X) [NCBI MSA distribution](https://www.ncbi.nlm.nih.gov/research/staff/schaffer/msa/)

The default sliced mode retains the archived terminal opening convention and residue–gap costs. Add `-g` to charge openings everywhere, or `-t` to make true pair-terminal gap columns cost zero. The archive's row-length, alignment and integer limits apply. Sliced mode uses its own safe incumbent and supports the built-in pair weighting or `-b` for equal weights. The draft gives conditional optimality for the chosen slices. It treats `-z` and the original positive-length `-f` input as separate modes.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Archive adapter](checks/prepare_msa.py), [slice code](checks/slices.inc), [DCA cut generator](checks/propose_slices.py), and [compiled-binary checker](checks/verify.py). The [recorded results](checks/results.json) include all three modes and comparisons with unsliced MSA.
- [Lean definitions](lean/SlicedMSA/Defs.lean) and [seven draft statements](lean/SlicedMSA/Main.lean), all with explicitly unfinished proofs. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). It pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Build and check the C extension

Run from this package using a new scratch directory beneath the indicated path. The adapter checks the NCBI archive's SHA-256 before extracting its C sources into the specified new directory.

```sh
package_dir="$PWD"
msa_scratch="$HOME/.local/state/agent-scratch/msa-slices"
mkdir -p "$msa_scratch"
curl -fL https://ftp.ncbi.nlm.nih.gov/pub/msa/msa.tar.Z -o "$msa_scratch/msa.tar.Z"
python checks/prepare_msa.py "$msa_scratch/msa.tar.Z" "$msa_scratch/build"
make -C "$msa_scratch/build" CFLAGS='-O1 -std=gnu89 -fcommon -include stdlib.h -include string.h' msa
python "$package_dir/checks/verify.py" "$msa_scratch/build/msa" "$msa_scratch"
```

Put an ungapped ASCII FASTA in the build directory, then run the generator and patched MSA from there. Input coordinates count consumed letters from zero. A rows file named `rows.fa` and slice file named `cuts.txt` fit the archived filename convention.

```sh
cd "$msa_scratch/build"
python "$package_dir/checks/propose_slices.py" rows.fa --limit 8 > cuts.txt
./msa -o -b -z cuts.txt rows.fa
```

The-Anh Vu-Le directed the research. OpenAI Codex developed the edge rule and archive extension, ran the checks, and drafted the manuscript and Lean. The historical idea, quasi-natural score, and MSA software remain credited to their respective authors.
