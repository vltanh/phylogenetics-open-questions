module

public import AllLevelsAPX.Reduction

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {T : Finset Triple} {a b : ℕ}

theorem dense_range (T : Finset Triple) :
    (support T).image (dense T) = range (support T).card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,h,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (dense_valid h)
  · rw [card_image_of_injOn dense_inj,card_range]

theorem support_range (T : Finset Triple) :
    support (renumbered T) = range (support T).card := by
  ext i
  rw [← dense_range,mem_image]
  constructor
  · intro hi
    obtain ⟨q,hq,hit⟩ := mem_biUnion.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have live : touches (rename p (dense T)) i := by simpa [touches,rename,dense] using hit
    rw [rename,touches_query] at live
    rcases live with rfl|rfl|rfl
    · exact ⟨_,in_support hp (Or.inl rfl),rfl⟩
    · exact ⟨_,in_support hp (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨_,in_support hp (Or.inr (Or.inr rfl)),rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨q,hq,hit⟩ := mem_biUnion.mp hj
    have hq' : rename q (dense T) ∈ renumbered T :=
      mem_image.mpr ⟨q,hq,rfl⟩
    apply in_support hq'
    rw [rename,touches_query]
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl|rfl <;> simp

theorem renamed_occurrence (T : Finset Triple) (ok : WellFormed T) (x : ℕ)
    (hx : x ∈ support T) :
    occurrence (renumbered T) (dense T x) = occurrence T x := by
  have eq : ((renumbered T).filter (fun p => touches p (dense T x))) =
      (T.filter (fun p => touches p x)).image (fun p => rename p (dense T)) := by
    change ((T.image (fun p => rename p (dense T))).filter _) = _
    rw [filter_image]
    apply congrArg (image (fun p => rename p (dense T)))
    apply filter_congr
    intro p hp
    rw [rename,touches_query,touches]
    have same {y : ℕ} (hy : touches p y) : dense T x = dense T y ↔ x = y :=
      ⟨dense_inj hx (in_support hp hy),congrArg _⟩
    rw [same (y:=p.1) (Or.inl rfl),same (y:=p.2.1) (Or.inr (Or.inl rfl)),
      same (y:=p.2.2) (Or.inr (Or.inr rfl))]
  simp only [occurrence,decide_eq_true_eq]
  convert (congrArg Finset.card eq).trans
    (card_image_of_injOn ((tuple_inj ok).mono (filter_subset _ _))) using 1 <;> congr 2

theorem renamed_cap (T : Finset Triple) (ok : WellFormed T) (c : ℕ)
    (h : ∀ x, occurrence T x ≤ c) (i : ℕ) : occurrence (renumbered T) i ≤ c := by
  by_cases hi : i ∈ range (support T).card
  · rw [← dense_range] at hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [renamed_occurrence T ok _ hx];exact h _
  · rw [← support_range] at hi
    unfold occurrence
    apply le_trans _ (Nat.zero_le c)
    apply Nat.le_of_eq
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have active : i = p.1 ∨ i = p.2.1 ∨ i = p.2.2 := of_decide_eq_true b
    exact hi (in_support a active)

theorem distinct_target (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) :
    let T := direct k D
    WellFormed T ∧ (renumbered T).card = baseDirect k D + D.A.length ∧
      ∀ i, occurrence (renumbered T) i ≤ frequency k Δ := by
  have good : WellFormed (direct k D) := cells_form ok k false true
  exact ⟨good,(renumber_count good).trans (direct_count k D ok),
    renamed_cap _ good _ (frequency_bound k hk D ok Δ deg)⟩

theorem direct_scale (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) :
    targetOpt k (direct k D) ≤ (2*packetSize k false+1)*sourceOpt D :=
  direct_l_constants k hk D ok (pattern_active k hk) (projection k hk rigid)

end AllLevelsAPX
