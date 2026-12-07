# Formal scope

| Manuscript step | Lean declarations |
| --- | --- |
| Section 2, ordered extension | `unique_extension_path` decodes every valid extension with the old rows and new ungapped row fixed. `mem_pathsWithPairs` and `paths_nodup` characterize the path enumeration by consumed prefixes and ensure each path appears once. |
| Extension mass and draw | `table_is_path_sum` proves weighted path summation at a fixed pair count. `extension_mass_is_likelihood_sum` groups the ordered-path likelihood by that count and includes the corresponding length factorial. `extension_mass_positive` and `traceback_probability` certify positive proposal mass and the pathwise probability. |
| Tree split | `split_join_inverse` gives the linear inverse in edge coordinates. `split_jacobian` computes the absolute determinant. |
| One-step transport | `joint_density_cancellation` proves the pointwise identity before integrating or summing over extension coordinates. |

The Lean column intensities are supplied weights. The manuscript proves marked-process projectivity and the continuous and discrete change of variables, then establishes expectation and convergence for the multinomial particle system. The executable checks exercise column root invariance and restriction, exact conditional traceback, the weighted flow and a finite resampling example.

The standalone Comparator checks the listed statements against the Solution. The Solution uses the standard axioms audited in `lean/scripts/Audit.lean`.
