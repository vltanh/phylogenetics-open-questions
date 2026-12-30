module

public import ExplicitCover.Embeddings
public import ExplicitCover.Darts

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {a b : Pick} {n : ℕ}

lemma odd_label (a : Pick) (j : ℕ) : 2*j+1 ∈ triple a ↔ j = a.1 := by
  simp [triple]
  omega

lemma even_label (a : Pick) (j : ℕ) : 2*j+2 ∈ triple a ↔ j = a.2 := by
  simp [triple]
  omega

lemma triple_anchor (a : Pick) : 0 ∈ triple a := mem_insert_self ..

lemma triple_nd (n : ℕ) : (tripleTree n).labels.Nodup := (Proof.references _ 0).1

/-- `lem:triplesize` Valid anchored triples in the comb on the vertices. -/
theorem Proof.triple_size (n : ℕ) (a : Pick) (l : a.1 < n) (r : a.2 < n) :
    (tripleTree n).labels.Nodup ∧ (tripleTree n).leaves.card = 2*n+1 ∧
    Target (tripleTree n) (triple a) ∧ 0 ∈ triple a ∧ (triple a).card = 3 := by
  refine ⟨triple_nd n,?_,⟨⟨_,triple_anchor _⟩,?_⟩,triple_anchor _,?_⟩
  · unfold tripleTree
    rw [(Proof.references _ 0).2.1,List.length_replicate]
  · intro z hz
    rw [tripleTree,combTree,(comb_form _ 0).2.2.2,List.length_replicate]
    simp [triple] at hz
    omega
  have d : 2*a.1+1 ≠ 2*a.2+2 := by omega
  simp [triple,card_pair d]

lemma triple_relation (l : a.1 < n) (r : a.2 < n)
    (da : a.1 ≠ a.2) (db : b.1 ≠ b.2) (s t : Bool) :
    Opposed ((tripleTree n).profile (triple a) s) ((tripleTree n).profile (triple b) t) ↔
      meets a b := by
  rw [tripleTree,combTree,comb_pair _ 0 (triple_anchor _) (triple_anchor _),List.length_replicate]
  simp only [opposite,odd_label,even_label,meets]
  constructor
  · rintro ⟨j,_,_,q⟩
    omega
  rintro (h|h)
  · exact ⟨a.1,by omega,by omega,by omega⟩
  exact ⟨a.2,by omega,by omega,by omega⟩

lemma coloring_congr {α : Type} {F : Finset α} {p q : α → α → Prop} {k : ℕ}
    (h : ∀ a ∈ F, ∀ b ∈ F, p a b ↔ q a b) :
    Coloring F p k ↔ Coloring F q k := by
  unfold Coloring
  exact exists_congr (fun _ => and_congr_right (fun _ => forall_congr' (fun a =>
    forall_congr' (fun ha => forall_congr' (fun b =>
      forall_congr' (fun hb => imp_congr_left (h a ha b hb)))))))

/-- `thm:triplemodes` Any choice of modes on the oriented edges. -/
theorem Proof.triple_modes (n k : ℕ) (E : List Pick) (hg : ValidGraph (range n) E)
    (mode : Pick → Bool) :
    Requests (tripleTree n) (darts E) triple mode k ↔ Coloring (range n) (GraphAdj E) (middle k) := by
  have t : ∀ a ∈ darts E, Target (tripleTree n) (triple a) := by
    intro a ha
    obtain ⟨l,r,_⟩ := dart_valid hg ha
    exact (Proof.triple_size n a (mem_range.mp l) (mem_range.mp r)).2.2.1
  rw [Proof.mixed_requests _ (triple_nd n) _ _ _ t,← Proof.dart_color _ _ hg]
  apply coloring_congr
  intro a ha b hb
  obtain ⟨l,r,d⟩ := dart_valid hg ha
  exact triple_relation (mem_range.mp l) (mem_range.mp r) d (dart_valid hg hb).2.2 _ _

/-- `thm:triple` An ordinary family of triples has the same budget equivalence. -/
theorem Proof.triple_reduction (n k : ℕ) (E : List Pick) (hg : ValidGraph (range n) E) :
    Coverable (tripleTree n) ((darts E).image triple) k ↔
      Coloring (range n) (GraphAdj E) (middle k) := by
  have same : Coverable (tripleTree n) ((darts E).image triple) k ↔
      Requests (tripleTree n) (darts E) triple (fun _ => false) k := by
    simp only [Coverable,Requests,Finset.forall_mem_image]
  exact same.trans (Proof.triple_modes _ _ _ hg _)

/-- `cor:budget` The budget and the number of graph colors both equal three. -/
theorem Proof.three (n : ℕ) (E : List Pick) (hg : ValidGraph (range n) E) :
    Coverable (tripleTree n) ((darts E).image triple) 3 ↔ Coloring (range n) (GraphAdj E) 3 := by
  rw [Proof.triple_reduction n 3 E hg,(Proof.middle_lower 3 le_rfl).2]

end ExplicitCover
