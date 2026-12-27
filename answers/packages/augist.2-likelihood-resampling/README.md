# Gene-topology likelihoods for AUGIST resampling

This draft addresses **augist.2**. It supplies a Mesquite 4.03 tree-scoring module for the multispecies-coalescent probability of rooted gene topologies and an exact resampling driver on a finite species-tree and branch-length panel. Each replicate uses one draw per locus, held fixed throughout the species-tree search.

The [paper](docs/paper.pdf) gives the likelihood recursion, exact finite-panel distribution and a counterexample showing why marginal locus distributions do not determine results for coupled draws. The [source audit](SOURCE_AUDIT.md) distinguishes the published STEM/STELLS resampling workflow from the original Mesquite integration request.

## Run the exact finite implementation

Use Python 3.10 or later.

    python checks/verify.py
    python checks/finite.py checks/example.json

Each input gene is a binary rooted topology expressed as nested pairs of unique allele labels. The associations map those labels to species. A species candidate is a leaf label or a binary object with a children field and an optional branch retention x. A leaf object can use a tip field and an optional x. Use quoted rational strings such as "1/2" for exact probabilities and retentions. The root's incoming value is unused. Retention x is exp(-t) for branch length t in coalescent units. All parameterizations of a topology share an ID. Input locus weights are conditional masses normalized per locus. All panel trees must have the same species leaf set.

The driver exactly profiles over the supplied panel separately for each draw. It assigns equal tie weight to distinct optimizing topologies and reports the probability of a draw with no positive candidate score.

## Use in Mesquite 4.03 build 1133

Build the scorer with JDK 17 against the official Mesquite Linux release, using an absolute path to its extracted Mesquite_Folder as MESQUITE_DIR.

    mkdir -p classes
    javac -cp "$MESQUITE_DIR:$MESQUITE_DIR/jars/*" -d classes \
      mesquite/augistlikelihood/*/*.java
    javac -cp "classes:$MESQUITE_DIR:$MESQUITE_DIR/jars/*" -d classes checks/VerifyMesquite.java
    java -Djava.awt.headless=true -cp "classes:$MESQUITE_DIR:$MESQUITE_DIR/jars/*" \
      mesquite.augistlikelihood.CoalescentBlockLikelihood.VerifyMesquite

The [official release](https://github.com/MesquiteProject/MesquiteCore/releases/tag/v4.03-build1133) is pinned to source commit **4a01994d5ee21ea48414d3cc42e3265f66c17372**. The Linux release tarball SHA-256 is **7721d46e40b4ef7486f140cc1d1c7e2956ad580f5c17c7714ce5a2be9891fefb**. The test used JDK **Temurin 17.0.21.1+2**. Mesquite and JDK binaries are external dependencies.

Copy the compiled **classes/mesquite/augistlikelihood** directory into **Mesquite_Folder/mesquite**, following Mesquite's third-party module installation procedure. Choose **MSC topology log likelihood (gene tree block)** as a species-tree criterion. Select the taxon association and a Tree Block Source supplying one rooted tree per locus. Stored replicate blocks can be generated independently.

    python checks/finite.py checks/example.json --export replicates.nex --repetitions 100 --seed 1

Open the NEXUS file and choose the SpeciesTaxa block for candidate species trees, the supplied taxon association, and **Stored Tree Blocks** for the gene source. Select or increment the replicate block between searches. The default unassigned branch length is 0.5 coalescent units and can be changed through **Set unassigned coalescent branch length**. Enter explicit coalescent-unit branch lengths when the model supplies them. The native scorer uses numerical log probabilities. Existing Mesquite tree-search policies determine the candidate set. A supplied full species-tree panel can also be evaluated one candidate at a time.

The headless test exercised real Mesquite tree and association objects and switched replicate blocks through the scorer. The GUI hiring path, historical AUGIST 2.x binary integration, and native continuous branch-length optimization remain untested. Conditional resampling frequencies describe the chosen panel and input genealogy distributions.

## Lean and Palomar

Lean 4.37.0-rc1 and Mathlib commit **31ce06eaadf4a200c0e1407c5f10953cf606b8f8** are pinned. Six Lean theorem proofs remain placeholders. Lean and Comparator compilation were deferred. The Lean targets capture the conditional factor, first-event integral and finite resampling algebra. The executable tree traversals and Mesquite API are described by the paper and code.

The [standalone Palomar archive](submission/palomar-submission.tar.gz) includes source, checks and manuscript. Verify against [SHA256SUMS](submission/SHA256SUMS). Regenerate it with **python checks/sync_palomar.py** followed by **python checks/package_submission.py**.

Jeffrey C. Oliver introduced AUGIST and posed the question. The-Anh Vu-Le directed the catalogue work. OpenAI Codex contributed the derivation, implementation, checks, manuscript and draft Lean. The published resampling studies and coalescent kernels are credited in the paper.
