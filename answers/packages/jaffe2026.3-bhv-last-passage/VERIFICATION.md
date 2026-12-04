# Verification

From the package root run `python checks/verify.py` and compare the output with [results.json](checks/results.json). The script implements the independently computed four-leaf BHV metric as a Euclidean metric cone over the clade-compatibility link. It tests the normal derivative at 8,100 synthetic pairs, including foreign endpoint topologies, and verifies the book loss comparisons, both four-leaf obstructions and localization constants.

Run `python checks/build_archive.py` to regenerate the standalone source archive. Its replay uses only the Python standard library. The paper PDF was rendered with Tectonic.

The pinned Lean draft has ten unfinished theorems in each of Challenge and Solution. Their statements encode the fold algebra, the localized first-variation implications, the last-passage event inclusion, the tail comparison and the witness bounds. They take the geometric derivatives and localization hypotheses as inputs. The manuscript supplies the BHV geometry, first-moment convergence and concentration proof. There are no unfinished definitions. Lean and Comparator compilation, elaboration and axiom auditing are deferred.
