module
public import SmallDuplication.Anchors
public import SmallDuplication.Cap

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}


lemma leaves_of_labels {F : Family n} {Q : Quartet n} {f : Fin 4 → Fin F.vertices}
    (lab : ∀ i, F.tree.label (f i) = some (Q i)) : 2 ≤ leafCount F := by
  let leaves := Finset.univ.filter fun x => (F.tree.label x).isSome
  have mem : ∀ i, f i ∈ leaves := by intro i; simp [leaves,lab]
  have sub : ({f 0,f 1} : Finset _) ⊆ leaves := by
    simp [Finset.insert_subset_iff,mem]
  have d : f 0 ≠ f 1 := (labels_inj lab).ne (by decide)
  simpa [d,leaves,leafCount] using Finset.card_le_card sub

lemma class_positive (g : IsBinaryTree G) (e : Edge G) (Q : Quartet n) (s : Split) :
    0 < (classes e Q s).card ↔ ∃ f, Admitted e Q f ∧ Displays G f s := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨f,a,b,adm,d,_⟩ := (Finset.mem_filter.mp h).2
    exact ⟨f,adm,d⟩
  · rintro ⟨f,adm,d⟩
    obtain ⟨a,b,ne,ha,hb,_⟩ :=
      g.anchors (fun i => by rw [adm.1 i]; simp) (labels_inj adm.1) d
    obtain ⟨z,hz,_⟩ := g.lca e a b
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,a,b,adm,d,ne,ha,hb,hz⟩⟩

theorem single_score (F : Family n)
    (single : ∀ u v x, F.tree.label u = some x → F.tree.label v = some x → u = v)
    (r : Option (Edge F.tree)) (hr : AllowedRoot F r) (Q : Quartet n) (s : Split) :
    score F r Q s = if FamilyDisplays F Q s then 1 else 0 := by
  cases r with
  | none =>
    have small : leafCount F ≤ 1 := hr
    have absent : ¬FamilyDisplays F Q s := by
      rintro ⟨_,lab,_⟩
      have := leaves_of_labels (F := F) lab
      omega
    simp [score,absent]
  | some e =>
    change IsBinaryTree F.tree ∧ RootMinimum e at hr
    split
    next h =>
      obtain ⟨_,lab,d⟩ := h
      simp [score,hr.1.classes_single e single lab d]
    next h =>
      have zero : ¬0 < (classes e Q s).card := by
        rw [class_positive hr.1]
        rintro ⟨f,adm,d⟩
        exact h ⟨f,adm.1,d⟩
      simp [score,Nat.eq_zero_of_not_pos zero]

theorem lower_all (F : Family n) (S : Quartet n → Split)
    (hle : leafCount F ≤ pureCount F)
    (single : F.proposalBirth = false →
      ∀ u v x, F.tree.label u = some x → F.tree.label v = some x → u = v)
    (r : Option (Edge F.tree)) (hr : AllowedRoot F r) (Q : Quartet n) (b : Split) :
    lowerMargin F S Q b ≤ margin F r S Q b := by
  cases t : F.proposalBirth with
  | false => simp [lowerMargin,t,margin,single_score F (single t) r hr]
  | true =>
    by_cases live : 0 < leafCount F
    · simpa [lowerMargin,t,live] using margin_bound F hle Q S b r hr
    have zero := Nat.eq_zero_of_not_pos live
    have low : 0 ≤ score F r Q (S Q) := by cases r <;> simp [score]
    have hi := score_bound F r hr Q b
    simp [zero] at hi
    simp [lowerMargin,t,live,margin,sub_nonneg.mpr (hi.trans low)]

end SmallDuplication
