# Coordinate descent on the dual

The [synthetic benchmark](neighbor_dual_bench.cpp) compares cyclic dual coordinate descent, its local distance update and accelerated primal projected gradient. The [observations](neighbor_dual_bench.csv) record gap relative to tolerance, objective and runtime. These are numerical methods distinct from the exact [block solver](../checks/blocks.py).

For a gradient vector $t\ge0$, minimize $\|B^\top t\|^2/2+(Bd)^\top t$. Write $H=BB^\top$ and $w=Bd+Ht$. A coordinate minimizer is $t_i'=\max(0,t_i-w_i/H_{ii})$. Add $(t_i'-t_i)H_{:,i}$ to the cached gradient. The bounded row support proved in the paper gives constant arithmetic cost for an update. The [rational check](verify_sparse_dual.py) tests this invariant and the quadratic decrease on finite instances. For related local projections see [Hütter et al., Section 4.1](https://arxiv.org/abs/1904.03136).

Compile with a C++17 compiler and pass taxon count, random seed and sweep limit as arguments. The generator uses noisy stars, sparse split weights and dense weights. The stopping criterion compares the feasible gap to $10^{-8}\|d\|^2$. Some star instances reach the sweep limit above tolerance. Rows for order 128 cover only part of the experiment. Timing depends on hardware and the implementation of the random distributions.
