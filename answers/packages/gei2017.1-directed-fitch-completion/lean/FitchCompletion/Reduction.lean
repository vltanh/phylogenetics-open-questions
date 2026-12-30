module

public import FitchCompletion.Counting

@[expose] public section

namespace FitchCompletion

theorem constructed_preserves {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∀ x y : Fin n ⊕ Fin M, amplify G x y → constructed S r x y := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [constructed_old_old]
      have hne : x ≠ y := fun he => hT.1 y (by simpa [he, amplify] using h)
      refine ⟨hne, ?_⟩
      cases hx : S x
      · exact Or.inl rfl
      · cases hy : S y
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hr x y hx hy h))
    | inr a => exact constructed_old_new S r x a
  | inr a =>
    cases y with
    | inl y => exact False.elim h
    | inr b => exact (constructed_new_new S r a b).mpr h

theorem selected_le_n {n : Nat} (S : Fin n → Bool) : selectedCount S ≤ n := by
  have h := List.countP_le_length (p := S) (l := List.finRange n)
  simpa [selectedCount] using h

/-- `lem:mark` The leaves missed by an anchor have increasing ranks on all induced arcs. -/
theorem anchor_chain {V : Type} (T : MarkedTree V) (a : V) :
    ∃ r : V → Nat, ∀ x y, x ≠ a → y ≠ a →
      ¬ T.arc a x → ¬ T.arc a y → T.arc x y → r x < r y := by
  exact anchor_rank T a

/-- `lem:forward` Any ranked subset gives a marked-tree completion with explicit cost bound. -/
theorem forward_realization {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        n*n+M*(n-selectedCount S) := by
  exact ⟨constructed S r, constructed_fitch S r,
    constructed_preserves G hT S r hr, constructed_cost_bound G S r⟩

theorem forward_bound {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hs : TransitiveSubset G k) :
    Completion (@amplify n M G) (M*(n-k)+n*n) := by
  obtain ⟨S, hk, r, hr⟩ := hs
  obtain ⟨H,hF,hS,h⟩ := forward_realization (M := M) G hT S r hr
  refine ⟨H,hF,hS,?_⟩
  have hd : n-selectedCount S ≤ n-k := by omega
  have hm := Nat.mul_le_mul_left M hd
  omega

theorem anchor_ranked {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (a : Fin M) :
    RankedOn G (anchorSet H a) := by
  classical
  obtain ⟨T, hT⟩ := hF
  obtain ⟨r, hr⟩ := anchor_chain T (.inr a)
  refine ⟨fun v => r (.inl v), ?_⟩
  intro x y hx hy hxy
  apply hr (.inl x) (.inl y) (by simp) (by simp)
  · intro h
    have hn : ¬ H (.inr a) (.inl x) := by simpa [anchorSet] using hx
    exact hn ((hT _ _).mpr h)
  · intro h
    have hn : ¬ H (.inr a) (.inl y) := by simpa [anchorSet] using hy
    exact hn ((hT _ _).mpr h)
  · exact (hT _ _).mp (hsuper _ _ hxy)

theorem exists_minOn {V : Type} (xs : List V) (f : V → Nat) (hne : xs ≠ []) :
    ∃ a ∈ xs, ∀ x ∈ xs, f a ≤ f x := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    by_cases hz : xs = []
    · subst xs
      exact ⟨a, by simp, by intro x hx; simpa using (List.mem_singleton.mp hx) ▸ Nat.le_refl (f a)⟩
    · obtain ⟨b, hb, hmin⟩ := ih hz
      by_cases hab : f a ≤ f b
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans hab (hmin x hx)
      · refine ⟨b, by simp [hb], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hmin x hx

/-- `lem:extract` A completion yields a ranked subset with an anchor lower bound. -/
theorem completion_extract {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      M*(n-selectedCount S) ≤ blockCost (vertices n M) (vertices n M) (amplify G) H := by
  classical
  let f : Fin M → Nat := fun a =>
    (List.finRange n).countP (fun v => decide (H (.inr a) (.inl v)))
  have hn : List.finRange M ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp at hl
    omega
  obtain ⟨a, ha, hmin⟩ := exists_minOn (List.finRange M) f hn
  refine ⟨anchorSet H a, anchor_ranked G H hF hsuper a, ?_⟩
  have hp := anchor_partition H a
  have he : f a = n-selectedCount (anchorSet H a) := by unfold f; omega
  have hlo := sumOn_lower (List.finRange M) f (f a) hmin
  simp only [List.length_finRange, he] at hlo
  have hc := cross_le_total (amplify G) H
  rw [cross_expansion] at hc
  exact Nat.le_trans hlo hc

/-- `thm:add` Exact threshold reduction for arbitrary sufficiently many anchors. -/
theorem reduction_iff {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) (hM : n*n < M) :
    TransitiveSubset G k ↔ Completion (@amplify n M G) (M*(n-k)+n*n) := by
  constructor
  · exact forward_bound G hT k
  · rintro ⟨H, hF, hsuper, hcost⟩
    obtain ⟨S, hS, hbound⟩ := completion_extract G H hF hsuper (by omega)
    refine ⟨S, ?_, hS⟩
    apply Classical.byContradiction
    intro hlt
    have hs : selectedCount S < k := by omega
    have hd : n-k+1 ≤ n-selectedCount S := by omega
    have hm := Nat.mul_le_mul_left M hd
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

/-- `thm:add` A quadratic choice of anchor count suffices. -/
theorem quadratic_reduction {n : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) :
    TransitiveSubset G k ↔
      Completion (@amplify n (n*n+1) G) ((n*n+1)*(n-k)+n*n) :=
  reduction_iff G hT k hk (by omega)

theorem amplify_tournament {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G) :
    Tournament (@amplify n M G) := by
  constructor
  · intro x; cases x with
    | inl x => exact hT.1 x
    | inr a => simp [amplify]
  · intro x y hne
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hT.2 x y (by intro h; exact hne (congrArg Sum.inl h))
      | inr a => simp [amplify]
    | inr a =>
      cases y with
      | inl x => simp [amplify]
      | inr b =>
        have hab : a.val ≠ b.val := fun h => hne (congrArg Sum.inr (Fin.ext h))
        simp only [amplify]
        omega

theorem vertex_count (n M : Nat) : (vertices n M).length = n+M := by
  simp [vertices]

end FitchCompletion
