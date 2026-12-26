# Open directions

The search uses a fixed list of allowed sibling pairs and complete gene trees. A model with missing taxa or constraints that depend on the selected rootings needs separate analysis.

A statistically consistent alternative must avoid the positive wrong-root gap on five taxa. Other questions include whether the population optimum can force the wrong unrooted topology, and whether the same bias holds for every larger taxon count.

The weighted quartet identities in `RootOptimization/Amplification.lean` apply to a potential clade substitution. Extending them to arbitrary trees requires control of gene roots inside the substituted clade.
