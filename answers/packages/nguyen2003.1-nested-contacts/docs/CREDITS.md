# Credits and proof scope

Hung Dinh Nguyen, Kunihito Yamamori, Ikuo Yoshihara and Moritoshi Yasunaga posed the PHGA improvement. The manuscript credits prior structure-scored alignments by the 3D-Coffee, contact map overlap and contact-based alignment authors and the related nested algorithms of Eddy and Stadler. The-Anh Vu-Le directed the draft. OpenAI Codex assisted with its proof, checker and Lean statements.

| Declaration | Remaining formal proof |
| --- | --- |
| table_upper | Use induction on the finite alignment derivation and take its split in the max-plus table. |
| table_attains | Choose a maximizing finite split and reconstruct the three components of a contact wrapper. |
| star_projects | Remove each insertion column belonging to another partner by deleting double gaps. |

The proof and time bounds are in the manuscript. The Lean code states optimizers with integer scores and a bottom element representing an impossible transition. It does not formalize the abstract time bounds or the PHGA executable. Lean compilation and Comparator were deferred.
