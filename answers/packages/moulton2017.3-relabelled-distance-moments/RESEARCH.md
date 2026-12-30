# Distance conventions and probability laws

[Moulton, Oldman and Wu](https://doi.org/10.1016/j.ipl.2017.03.002) use the labelled trinet symmetric difference in Section 2 and the full multiset cluster symmetric difference in Section 5. Section 6 asks for analytical expectations and variances. The [paper](docs/paper.pdf) treats both distances and the sum of the binet and trinet symmetric differences. For a comparison based on trees see [Steel and Penny](https://doi.org/10.1093/sysbio/42.2.126).

The conditional null law fixes the shapes. A common uniform relative permutation acts on every restriction and cluster, so the variance uses ordered pairs with their joint incidence data. The shape mixture includes variation between conditional means. For the uniform labelled model each unlabelled shape receives weight inversely proportional to the order of its automorphism group. The model uses a bifurcating root and permits triangles.

The [restriction calculator](checks/local_moments.py) implements the lowest stable ancestor and suppression definition and treats labels as positions. The [shape calculator](checks/uniform.py) uses the root decomposition and the [tests](checks/check_local.py) compare direct labelled enumeration with the weighted calculation.
