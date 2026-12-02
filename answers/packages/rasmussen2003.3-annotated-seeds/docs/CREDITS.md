# Credits and proof scope

T. K. Rasmussen and T. Krink proposed using partial alignments for initialization. Krogh and coauthors described aligned seeds for profile HMMs. Dempster, Laird and Rubin developed the EM likelihood argument. The-Anh Vu-Le directed this draft. OpenAI Codex assisted with the derivations, checker and Lean statements.

| Declaration | Remaining formal proof |
| --- | --- |
| variational_identity | Factor the ratio of joint probabilities into observed likelihood and posterior factors. |
| event_entropy | Sum the two constant likelihood ratios inside and outside the annotation event. |
| count_expansion | Expand the joint path product and interchange the finite sums. |
| certificate | Apply nonnegativity of relative entropy to the variational identity. |
| positive_m_step | Normalize the pseudo-counts and apply the variational optimum on a row. |

The Lean files state the finite one-sequence identities and row guarantee. The manuscript sums the certificates over sequences and describes the forward-backward implementation and original PSO–EA interface. Compilation and Comparator were deferred.
