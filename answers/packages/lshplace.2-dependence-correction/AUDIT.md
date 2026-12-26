# Local placement and dependence

[Brown and Truszkowski](https://doi.org/10.1142/9789814447973_0031), Section 3.4, page 315, use a three-distance score and leave dependence between reconstructions open. The obstruction here assumes full-reference marginal likelihood ancestral calls, and both competing edges must enter the search.

[LSHTree](https://arxiv.org/abs/1111.0379) discusses errors coupled to mutations on shared paths. The [thesis](https://uwspace.uwaterloo.ca/items/c63aa2a9-0141-438a-9115-b59ee9690100) discusses likelihood refinement. The analysis here concerns the distance phase. [Roch](https://arxiv.org/abs/1108.5781) develops distance averaging and linear reconstruction. The confidence calculation uses [Hoeffding’s inequality](https://doi.org/10.1080/01621459.1963.10500830) across independent sites.
