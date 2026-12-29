# Credits

James Willson, Mrinmoy Saha Roddur, Baqiao Liu, Paul Zaharias and Tandy Warnow posed this question and introduced DISCO. Their Algorithm 1 is the pruning algorithm used here, and their Theorem 1 supplies the oracle GDL quartet property. See pp. 612–614 and the closing Discussion on p. 627. [DISCO paper](https://doi.org/10.1093/sysbio/syab070)

Chao Zhang, Celine Scornavacca, Erin K. Molloy and Siavash Mirarab introduced the ASTRAL-Pro quartet objective and rooting and tagging procedure used by DISCO. The repository's small-loss result for `astral-pro.2` uses ASTRAL-Pro's speciation-driven quartet equivalence classes. This package analyzes the output of Algorithm 1. [ASTRAL-Pro paper](https://doi.org/10.1093/molbev/msaa139) · [Prior answer package](https://github.com/vltanh/phylogenetics-open-questions/pull/1189)

Hakim, Ratul and Bayzid, and Shekhar, Roch and Mirarab provide related consistency and sample-complexity results in their respective settings. The manuscript identifies the relevant differences. [wQFM-DISCO](https://doi.org/10.1093/bioadv/vbae189) · [ASTRAL sample complexity](https://doi.org/10.1109/TCBB.2017.2757930)

OpenAI Codex derived and drafted the added results, created the executable checks and prepared the draft Lean and Palomar sources. The-Anh Vu-Le directed the research. The original authors have not been contacted for endorsement.
