# Palomar verification snapshot

The research drafts are maintained in the corresponding directories on the main branch. This branch collects their selected standalone Lean projects in one checkout.

Source commit on main: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

A submission selects one comparator configuration and its matching metadata from this table. Use the full commit SHA of this snapshot when selecting the checkout.

| Project | Comparator configuration | Metadata | Statements |
| --- | --- | --- | ---: |
| clifton2023.2-minimum-universal-trees | [Comparator](clifton2023.2-minimum-universal-trees/lean/palomar/UniversalMinimum/comparator.json) | [Metadata](clifton2023.2-minimum-universal-trees/lean/palomar/UniversalMinimum/formalization.yaml) | 3 |
| fischer2023-balance.11-rogers-symmetry-spectrum | [Comparator](fischer2023-balance.11-rogers-symmetry-spectrum/lean/palomar/SymmetrySpectrum/comparator.json) | [Metadata](fischer2023-balance.11-rogers-symmetry-spectrum/lean/palomar/SymmetrySpectrum/formalization.yaml) | 6 |
| fischer2023-balance.38-rooted-quartet-maximum | [Comparator](fischer2023-balance.38-rooted-quartet-maximum/lean/palomar/QuartetMaximum/comparator.json) | [Metadata](fischer2023-balance.38-rooted-quartet-maximum/lean/palomar/QuartetMaximum/formalization.yaml) | 5 |
| fischer2023-balance.48-maximum-width | [Comparator](fischer2023-balance.48-maximum-width/lean/palomar/MaximumWidth/comparator.json) | [Metadata](fischer2023-balance.48-maximum-width/lean/palomar/MaximumWidth/formalization.yaml) | 16 |
| hellmuth2019.1-treenet-reconciliation | [Comparator](hellmuth2019.1-treenet-reconciliation/lean/palomar/TreeNet/comparator.json) | [Metadata](hellmuth2019.1-treenet-reconciliation/lean/palomar/TreeNet/formalization.yaml) | 4 |
| huber2022.3-macaron-suppression | [Comparator](huber2022.3-macaron-suppression/lean/palomar/MacaronSuppression/comparator.json) | [Metadata](huber2022.3-macaron-suppression/lean/palomar/MacaronSuppression/formalization.yaml) | 3 |
| sanderson2010.2-single-taxon-acquisition | [Comparator](sanderson2010.2-single-taxon-acquisition/lean/palomar/Acquisition/comparator.json) | [Metadata](sanderson2010.2-single-taxon-acquisition/lean/palomar/Acquisition/formalization.yaml) | 5 |
| sanderson2010.3-effective-tree-size | [Comparator](sanderson2010.3-effective-tree-size/lean/palomar/EffectiveSize/comparator.json) | [Metadata](sanderson2010.3-effective-tree-size/lean/palomar/EffectiveSize/formalization.yaml) | 7 |

The two adjacent distance-reconstruction directories provide the graph and Python dependencies of the macaron manuscript. Its selected Palomar Lean project depends only on Mathlib.
