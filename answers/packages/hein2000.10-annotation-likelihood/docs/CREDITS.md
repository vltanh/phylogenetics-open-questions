# Credits and proof scope

Jotun Hein and coauthors posed the function-modeling direction in statistical homology testing. Barbara E. Engelhardt, Michael I. Jordan, Kathryn E. Muratore and Steven E. Brenner developed the SIFTER model. The-Anh Vu-Le directed this draft. OpenAI Codex assisted with the proofs, checks and Lean drafting.

| Declaration | Remaining formal proof |
| --- | --- |
| reversible_branches | Use detailed balance on the first edge and contract the product matrix. |
| unchanged_marginals | Sum one annotation out and use the row-sum or stationarity identity. |
| mixture_factorization | Divide the joint likelihood by the sequence-only mixture. |
| missing_cancels | Use that the sequence-only weights normalize. |
| mixed_spectrum | Distribute the time mixture over the assumed spectral expansion. |
| spectral_bound | Use finite Cauchy–Schwarz for the nonconstant modes. |
| expected_log_evidence | Recognize finite relative entropy with product marginals. |

The Lean code states finite-support mixture algebra and uses the weighted spectral expansion as a hypothesis. The continuous-time reversible chain and derivation of that expansion appear in the manuscript. Compilation and Comparator were deferred.
