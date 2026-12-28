import GalledMinors.Minors

namespace GalledMinorsChallenge
open GalledMinors

theorem arbitrary_clique_minors (n : ℕ) (hn : 0 < n) :
    BinaryNetwork (@Arc n) (root n hn) ∧ TreeChild (@Arc n) ∧ Temporal (@Arc n) ∧
    ContemporaneousTemporal (@Arc n) ∧ Galled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    Nonempty (CliqueMinor (Undirected (@Arc n)) n) ∧
    Nonempty (CliqueMinor (Moral (@Arc n)) n) :=
  GalledMinors.arbitrary_clique_minors n hn

theorem no_hybrid_ancestor {n : ℕ} (r s : Vertex n)
    (hr : Hybrid Arc r) (hs : Hybrid Arc s) :
    ¬ Relation.TransGen Arc r s :=
  GalledMinors.no_hybrid_ancestor r s hr hs

end GalledMinorsChallenge
