module

public import LongEdgeParsimony.Minimum

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}


theorem cut_submodular (T : LongEdgeParsimony.BinaryTree V) (A B : Finset V) :
    (Boundary T (A ∩ B)).card + (Boundary T (A ∪ B)).card ≤
    (Boundary T A).card + (Boundary T B).card := by
  have hδ (U : Finset V) :
      (Boundary T U).card = ∑ e ∈ Edges T, if e ∈ Boundary T U then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,Boundary,inter_eq_right.mpr (filter_subset _ _)]
  simp_rw [hδ]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have hc (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
      (if (a ∧ b) ≠ (c ∧ d) then 1 else 0) + (if (a ∨ b) ≠ (c ∨ d) then 1 else 0) ≤
      (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) := by
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
      simp [ha,hb,hc,hd]
  simp only [boundary_iff _ _ _ he, mem_inter,mem_union]
  exact hc _ _ _ _

def OptSide (T : LongEdgeParsimony.BinaryTree V) (s : V → Bool) (a : Bool) (U : Finset V) :=
  (∀ v ∈ Leaves T, v ∈ U ↔ s v = a) ∧
    (Boundary T U).card = Minimum (BitsCost T) T s

theorem opt_side_cost (T : LongEdgeParsimony.BinaryTree V) (s : V → Bool) (a : Bool)
    (U : Finset V) (h : ∀ v ∈ Leaves T, v ∈ U ↔ s v = a) :
    Minimum (BitsCost T) T s ≤ (Boundary T U).card := by
  have hf : Fits T s (readBit U a) := by
    intro v hv
    rw [readBit]
    simp only [h v hv]
    cases s v <;> cases a <;> simp
  simpa only [BitsCost,read_boundary] using minimum_le T (BitsCost T) s _ hf

def truth (s : V → Bool) (a : Bool) := univ.filter fun v => s v = a

theorem truth_opt (T : LongEdgeParsimony.BinaryTree V) (s A : V → Bool) (a : Bool)
    (hf : Fits T s A) (hc : BitsCost T A = Minimum (BitsCost T) T s) :
    OptSide T s a (truth A a) := by
  refine ⟨fun v hv => by simp [truth,hf v hv],?_⟩
  rw [← hc, BitsCost]
  cases a with
  | true => rfl
  | false =>
    have he : truth A false = (truth A true)ᶜ := by
      ext v
      cases hv : A v <;> simp [truth,hv]
    rw [he,boundary_complement]
    rfl

theorem minimal_side (T : LongEdgeParsimony.BinaryTree V) (s : V → Bool) (a : Bool) :
    ∃ A, Fits T s A ∧ BitsCost T A = Minimum (BitsCost T) T s ∧
      ∀ U, OptSide T s a U → (truth A a).card ≤ U.card := by
  classical
  obtain ⟨Y,hy,he⟩ := minimum_attained T (BitsCost T) s
  let F := univ.filter fun U => OptSide T s a U
  have hn : F.Nonempty :=
    ⟨truth Y a,mem_filter.mpr ⟨mem_univ _,truth_opt T s Y a hy he.symm⟩⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image F card hn
  have h := (mem_filter.mp hu).2
  refine ⟨readBit U a, ?_, ?_, ?_⟩
  · intro v hv
    simp only [readBit,h.1 v hv]
    cases s v <;> cases a <;> simp
  · rw [BitsCost,read_boundary,h.2]
  · have he : truth (readBit U a) a = U := by
      ext v
      by_cases hv : v ∈ U <;> cases a <;> simp [truth,readBit,hv]
    rw [he]
    exact fun _ hu => hmin _ (mem_filter.mpr ⟨mem_univ _,hu⟩)

theorem opt_side_subset (T : LongEdgeParsimony.BinaryTree V) (s t : V → Bool) (a c : Bool)
    (U W : Finset V) (hu : OptSide T s a U) (hw : OptSide T t c W)
    (hm : ∀ Y, OptSide T s a Y → U.card ≤ Y.card)
    (h : ∀ v ∈ Leaves T, s v = a → t v = c) : U ⊆ W := by
  have hi (v) (hv : v ∈ Leaves T) : v ∈ U ∩ W ↔ s v = a := by
    rw [mem_inter,hu.1 v hv,hw.1 v hv]
    exact and_iff_left_of_imp (h v hv)
  have hj (v) (hv : v ∈ Leaves T) : v ∈ U ∪ W ↔ t v = c := by
    rw [mem_union,hu.1 v hv,hw.1 v hv]
    exact or_iff_right_of_imp (h v hv)
  have hu' := opt_side_cost T s a _ hi
  have hw' := opt_side_cost T t c _ hj
  have hδ := cut_submodular T U W
  rw [hu.2,hw.2] at hδ
  have he := hm (U ∩ W) ⟨hi,by omega⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left he)

/-- Minimum binary extensions with simultaneous pairwise eligibility on every topology. -/
theorem eligible_minima {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) :
    ∃ A : V → Bits b, Fits T D A ∧
      (∀ i, BitsCost T (fun v => A v i) = Minimum (BitsCost T) T (fun v => D v i)) ∧
      ∀ v, Eligible D T Finset.univ (A v) := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Leaves T).card by have := vertex_count T; omega)
  choose X hX hx hm using (fun i => minimal_side T (fun v => D v i) (! D r i))
  refine ⟨fun v i => X i v, fun v hv => funext (fun i => hX i v hv), hx, ?_⟩
  intro v i _ j _
  have aux (i j : Fin b) (h : X i v ≠ D r i) : PatternsOn D T i j (X i v) (X j v) := by
    by_contra hn
    have ha : X i v = !D r i := by
      cases hi : X i v <;> cases hi' : D r i <;> simp [hi,hi'] at h ⊢
    have ht := truth_opt T _ _ (! D r i) (hX i) (hx i)
    have ht' := truth_opt T _ _ (! X j v) (hX j) (hx j)
    have hs : ∀ u ∈ Leaves T, D u i = (!D r i) → D u j = (!X j v) := by
      intro u hu hi
      have hne : D u j ≠ X j v := fun he => hn ⟨u,hu,hi.trans ha.symm,he⟩
      cases h₁ : D u j <;> cases h₂ : X j v <;> simp [h₁,h₂] at hne ⊢
    have sub := opt_side_subset T _ _ _ _ _ _ ht ht' (hm i) hs
    have hv : v ∈ truth (X i) (! D r i) := by simp [truth,ha]
    have := sub hv
    cases hj : X j v <;> simp [truth,hj] at this
  by_cases hi : X i v = D r i
  · by_cases hj : X j v = D r j
    · exact ⟨r,hr,hi.symm,hj.symm⟩
    obtain ⟨u,hu,hj,hi⟩ := aux j i hj
    exact ⟨u,hu,hi,hj⟩
  exact aux i j hi

end LongEdgeParsimonyProof
