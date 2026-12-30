# Sources and model

[Zhang, sections 2.4 and 5](https://arxiv.org/pdf/1003.1204)
defines the cost by counting LCA paths on each species branch.
When labels are missing, restrict the species tree before counting.
Several copies of a label may reach the same terminal branch separately.

[Lin, Burleigh and Eulenstein, Theorems 1 and 2](https://doi.org/10.1186/1471-2105-13-S10-S12)
give the Pareto property and the decomposition at strict-consensus nodes.
The kernel applies these results to complete singly labelled gene trees.
The representative argument for repeated copies does not require the
Pareto property.

[Byrka, Guillemot and Jansson, Corollary 4](https://doi.org/10.1016/j.dam.2010.03.004)
gives W[2]-hardness for minimum rooted triplets inconsistency.
An induced species triplet has only one potentially discordant clade.
It costs exactly one when it disagrees with the gene. The identity
reduction preserves every tree score and the decision budget.
