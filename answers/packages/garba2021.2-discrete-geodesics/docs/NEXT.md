# Remaining discrete geodesic gate

The question remains **Partial**. The estimates produce paths whose length is
arbitrarily close to a given boundary path, not a minimizing positive path.

The next useful target is a complete metric argument, not further finite numerical
testing:

1. Give every compact tree-parameter cube the edge-flip angle coordinates
   `theta_e ∈ [0, π/4]`. Prove the full character map is Lipschitz from these
   cubes into the intrinsic metric of the full edge-product character image.
2. Use the finite collection of cubes to establish compactness in that intrinsic
   metric, then prove the required compact length-space minimizer theorem.
3. Use the present regularization certificate to compare the metric on positive
   character laws with the restriction of the full-image intrinsic metric.
4. Settle whether some minimizing full-image path between two positive endpoints
   avoids every coincident-leaf stratum. A proof of this last step would answer
   the original discrete-model question; a forced-collision example would refute it.

These are proposed next steps, not results claimed or axiomatized in the Lean
package. The known Gaussian completeness proof does not establish them. A
numerically small probability along a computed path cannot settle the last step.
