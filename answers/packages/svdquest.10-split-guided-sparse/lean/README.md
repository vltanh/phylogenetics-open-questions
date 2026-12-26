# SparseQuest

Run `lake build` followed by `lake env lean scripts/Audit.lean` on the pinned toolchain. [Challenge](palomar/SparseQuest/Challenge.lean) imports the split, pair-screening, decision-plan and witness-family definitions. [Solution](palomar/SparseQuest/Solution.lean) uses the checked library. The audit checks every declaration in each library module and Solution and requires all comparison targets. It allows only propositional extensionality, classical choice and quotient soundness.

[Design](SparseQuest/Design.lean) defines adversarial replies and fresh or fixed decision plans. [Sharp](SparseQuest/Sharp.lean) combines the recovery plans and lower bounds on the pendant-triple construction.

[Statement and proof map](../docs/REPORT.md) · [Source interpretation](../docs/PRIOR_WORK.md)
