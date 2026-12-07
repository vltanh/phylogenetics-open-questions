# Site-rate classes in Neyman's triplet experiment

Neyman's observations distinguish all equal, each of the possible equal pairs, and all distinct. The comparison in Section 3 allows a common finite alphabet and proposes retaining distinctions between sites such as hot and cold classes. [Neyman, pp. 9 to 11](https://doi.org/10.1016/B978-0-12-307550-5.50005-8)

Let $L_g(a,b,c)$ be the probability of a labelled triple from rate class $g$. On a common tree, each edge transition can be computed using the class-specific scaling $Q_g=r_gQ$ of a common generator. For an observed equality class $h$, set $p_{gh}$ to the sum of $L_g$ over the labelled triples in that class. The cells partition the labelled outcomes. On a binary alphabet the all-distinct cell has probability zero. [Yang, fixed-rate and discrete-rate likelihood, Eqs. (11) and (12)](https://scispace.com/pdf/maximum-likelihood-phylogenetic-estimation-from-dna-368ndqbgd9.pdf#page=3)

If class labels are observed and site patterns are independent conditional on those labels, the sites within each class have common cell probabilities. A class of size $n_g$ with count row $c_g$ has mass
[
  \frac{n_g!}{\prod_h c_{gh}!}\prod_h p_{gh}^{c_{gh}} .
]
The coefficient counts sequences with the specified histogram. The joint mass is the product of the row masses, including a factor of one for an empty row. If the class of each site instead has an independent hidden draw with probabilities $w_g$, then the cell probabilities are $q_h=\sum_g w_gp_{gh}$. The count law is a single multinomial with probabilities $q_h$. The same hidden class is shared by all branches at one site. A hidden rate shared across sites would in general induce dependence between their observations. [Combined partition likelihoods](https://doi.org/10.1007/BF02352289)

Lean proves the all-distinct predicate, cell normalization, commutation with rate mixing, the single-row histogram law, the observed row product and the latent count law. Its multinomial coefficient is the cardinality of the histogram fiber. The factorial evaluation follows by arranging the indicated category multiplicities and is exercised by the exact checker. Branch transition probabilities enter as labelled site masses. [Lean statements](lean/NeymanSiteClasses/Main.lean) · [Exact enumeration](checks/verify.py)
