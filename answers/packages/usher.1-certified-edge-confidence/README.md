# Finite-sample edge confidence for phylogenetic placement

Question `usher.1` asks for usable uncertainty of sample placement on a reference phylogeny. This draft gives a confidence set for the attachment edge of one query. It conditions on a specified fixed reference tree and substitution model. The confidence level applies at finite alignment length and simultaneously over prefixes under the model.

The Jukes–Cantor implementation bounds likelihoods on continuous attachment and pendant length ranges. It keeps unresolved edges in the set and can certify exclusions without bootstrapping or reoptimizing the reference tree. See the paper for the relationship to pplacer, SPRTA and Fast APPLES-2 and the scope of the guarantee.

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean draft status](docs/FORMALIZATION.md) · [Palomar source archive](submission/palomar-submission.tar.gz)

Run `python3 checks/verify.py` to reproduce the exact arithmetic checks and seeded synthetic examples. The standard-library program tests the conditional likelihood identity, interval bounds and small conditional coverage distributions. Run `python3 checks/package_submission.py` to rebuild the submission archive.

Yatish Turakhia and coauthors posed the placement uncertainty question. Larry Wasserman, Aaditya Ramdas and Sivaraman Balakrishnan developed universal inference. The-Anh Vu-Le directed this draft research with OpenAI Codex assistance.
