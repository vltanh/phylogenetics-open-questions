module

public import FSAAnnealing.Model

public section

namespace FSAAnnealingVerified

open FSAAnnealing

theorem projects_precedence {V W : Type*} (arc : V → V → Prop)
    (q : V → W) {x y : V} (hxy : Relation.TransGen arc x y) :
    Relation.TransGen (quotientRel arc q) (q x) (q y) := by
  induction hxy with
  | single h => exact .single ⟨_, _, rfl, rfl, h⟩
  | tail _ h ih => exact .tail ih ⟨_, _, rfl, rfl, h⟩

private def lifted {V W : Type*} (arc : V → V → Prop) (q : V → W)
    (a b : W) : Prop :=
  ∃ x y, q x = a ∧ q y = b ∧ Relation.TransGen arc x y

private theorem lifted_trans {V W : Type*} {arc : V → V → Prop} {q : V → W}
    {contracted : Set W}
    (hq : ∀ x y, q x = q y → x = y ∨ q x ∈ contracted)
    {a b c : W} (hbc : b ∉ contracted)
    (hab : lifted arc q a b) (hbc' : lifted arc q b c) : lifted arc q a c := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hab
  obtain ⟨z, w, hz, hw, hzw⟩ := hbc'
  have hyz : y = z := (hq y z (hy.trans hz.symm)).resolve_right (hy ▸ hbc)
  exact ⟨x, w, hx, hw, hxy.trans (hyz ▸ hzw)⟩

private theorem compress {V W : Type*} {arc : V → V → Prop} {q : V → W}
    {contracted : Set W}
    (hq : ∀ x y, q x = q y → x = y ∨ q x ∈ contracted)
    {a b : W} (h : Relation.TransGen (quotientRel arc q) a b) :
    lifted arc q a b ∨
      ∃ c d, lifted arc q a c ∧ c ∈ contracted ∧
        Relation.ReflTransGen (interactionRel arc q contracted) c d ∧
        d ∈ contracted ∧ lifted arc q d b := by
  classical
  induction h with
  | single hab =>
    obtain ⟨x, y, hx, hy, hxy⟩ := hab
    exact Or.inl ⟨x, y, hx, hy, .single hxy⟩
  | @tail b c _ hbc ih =>
    obtain ⟨x, y, hx, hy, hxy⟩ := hbc
    have last : lifted arc q b c := ⟨x, y, hx, hy, .single hxy⟩
    rcases ih with hab | ⟨i, j, hai, hi, hij, hj, hjb⟩
    · by_cases hb : b ∈ contracted
      · exact Or.inr ⟨b, b, hab, hb, .refl, hb, last⟩
      · exact Or.inl (lifted_trans hq hb hab last)
    · by_cases hb : b ∈ contracted
      · exact Or.inr ⟨i, b, hai, hi, .tail hij ⟨hj, hb, hjb⟩, hb, last⟩
      · exact Or.inr ⟨i, j, hai, hi, hij, hj, lifted_trans hq hb hjb last⟩

theorem interaction_detects_cycles {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (contracted : Set W) (hDag : Acyclic arc)
    (hq : ∀ x y, q x = q y → x = y ∨ q x ∈ contracted) :
    Acyclic (quotientRel arc q) ↔ Acyclic (interactionRel arc q contracted) := by
  classical
  constructor
  · intro h a haa
    have project {i j : W} (path : Relation.TransGen (interactionRel arc q contracted) i j) :
        Relation.TransGen (quotientRel arc q) i j := by
      induction path with
      | single h =>
        obtain ⟨_, _, x, y, hx, hy, hxy⟩ := h
        simpa [hx, hy] using projects_precedence arc q hxy
      | tail _ h ih =>
        obtain ⟨_, _, x, y, hx, hy, hxy⟩ := h
        exact ih.trans (by simpa [hx, hy] using projects_precedence arc q hxy)
    exact h a (project haa)
  · intro h a haa
    rcases compress hq haa with lift | ⟨i, j, hai, hi, hij, hj, hja⟩
    · by_cases ha : a ∈ contracted
      · exact h a (.single ⟨ha, ha, lift⟩)
      · obtain ⟨x, y, hx, hy, hxy⟩ := lift
        obtain rfl := (hq x y (hx.trans hy.symm)).resolve_right (hx ▸ ha)
        exact hDag x hxy
    · by_cases ha : a ∈ contracted
      · apply h a
        exact (Relation.TransGen.single ⟨ha, hi, hai⟩).trans_left hij |>.tail ⟨hj, ha, hja⟩
      · apply h i
        exact Relation.TransGen.trans_right hij (.single ⟨hj, hi, lifted_trans hq ha hja hai⟩)

theorem interaction_subset {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (small large : Set W) (hsub : small ⊆ large)
    (hDag : Acyclic (interactionRel arc q large)) :
    Acyclic (interactionRel arc q small) := by
  intro a haa
  apply hDag a
  have lift {i j : W} (path : Relation.TransGen (interactionRel arc q small) i j) :
      Relation.TransGen (interactionRel arc q large) i j := by
    induction path with
    | single h => exact .single ⟨hsub h.1, hsub h.2.1, h.2.2⟩
    | tail _ h ih => exact .tail ih ⟨hsub h.1, hsub h.2.1, h.2.2⟩
  exact lift haa


open scoped BigOperators in
theorem aggregate_priority_upper {I : Type*} (parts : Finset I)
    (n d : I → ℝ) (bound : Value)
    (hd : ∀ i ∈ parts, 0 ≤ d i)
    (hz : ∀ i ∈ parts, d i = 0 → 0 ≤ n i)
    (hb : ∀ i ∈ parts, quotientPriority (n i) (d i) ≤ bound) :
    quotientPriority (∑ i ∈ parts, n i) (∑ i ∈ parts, d i) ≤ bound := by
  classical
  cases bound with
  | none =>
    change quotientPriority _ _ ≤ ⊥
    have hd0 : ∀ i ∈ parts, d i = 0 := by
      intro i hi
      by_contra hne
      have hpos := lt_of_le_of_ne (hd i hi) (Ne.symm hne)
      have h := hb i hi
      change quotientPriority _ _ ≤ ⊥ at h
      simp [quotientPriority, hpos] at h
    have hn0 : ∀ i ∈ parts, n i = 0 := by
      intro i hi
      have hn := hz i hi (hd0 i hi)
      by_contra hne
      have hpos := lt_of_le_of_ne hn (Ne.symm hne)
      have h := hb i hi
      change quotientPriority _ _ ≤ ⊥ at h
      simp [quotientPriority, hd0 i hi, hpos] at h
    have hds : (∑ i ∈ parts, d i) = 0 := Finset.sum_eq_zero hd0
    have hns : (∑ i ∈ parts, n i) = 0 := Finset.sum_eq_zero hn0
    simp [quotientPriority, hns, hds]
  | some b =>
    cases b with
    | top =>
      change quotientPriority _ _ ≤ (⊤ : Value)
      exact le_top
    | coe r =>
      change ∀ i ∈ parts, quotientPriority (n i) (d i) ≤ ((r : WithTop ℝ) : Value) at hb
      change quotientPriority _ _ ≤ ((r : WithTop ℝ) : Value)
      have term : ∀ i ∈ parts, n i ≤ r * d i := by
        intro i hi
        rcases (hd i hi).eq_or_lt with hzero | hpos
        · have hzero := hzero.symm
          have h := hb i hi
          by_contra nh
          have hnpos : 0 < n i := by simpa [hzero] using (lt_of_not_ge nh)
          simp [quotientPriority, hzero, hnpos] at h
        · apply (div_le_iff₀ hpos).mp
          have h := hb i hi
          simpa [quotientPriority, hpos] using h
      have total : (∑ i ∈ parts, n i) ≤ r * (∑ i ∈ parts, d i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum term
      have hdtotal := Finset.sum_nonneg hd
      rcases hdtotal.eq_or_lt with hzero | hpos
      · have hzero := hzero.symm
        have hn : ¬ 0 < ∑ i ∈ parts, n i := by
          apply not_lt.mpr
          simpa [hzero] using total
        simp [quotientPriority, hzero, hn]
      · have h := (div_le_iff₀ hpos).mpr total
        simpa [quotientPriority, hpos] using h

theorem quotient_factor_acyclic {V W U : Type*} (arc : V → V → Prop)
    (small : V → W) (large : V → U) (finish : W → U)
    (factor : ∀ x, finish (small x) = large x)
    (hDag : Acyclic (quotientRel arc large)) :
    Acyclic (quotientRel arc small) := by
  intro a cycle
  apply hDag (finish a)
  have lift {i j : W} (path : Relation.TransGen (quotientRel arc small) i j) :
      Relation.TransGen (quotientRel arc large) (finish i) (finish j) := by
    induction path with
    | single h =>
      obtain ⟨x, y, hx, hy, hxy⟩ := h
      exact .single ⟨x, y, (factor x).symm.trans (congrArg finish hx),
        (factor y).symm.trans (congrArg finish hy), hxy⟩
    | tail _ h ih =>
      obtain ⟨x, y, hx, hy, hxy⟩ := h
      exact .tail ih ⟨x, y, (factor x).symm.trans (congrArg finish hx),
        (factor y).symm.trans (congrArg finish hy), hxy⟩
  exact lift cycle

/-- Sorting the remaining moves suffices once their legality and the strict priority gap
    at each residual partition have been established. -/
theorem exact_greedy_prefix_of_residual {R : Type*} [Fintype R] [DecidableEq R]
    (inst : Instance R) (p : Partition R) (batch : List (Move R))
    (sorted : batch.Pairwise (higher inst))
    (residual : ∀ pre e tail, batch = pre ++ e :: tail →
      let current := pre.foldl (fun state move => contract state [move]) p
      accepted inst current e ∧
      ∀ f, accepted inst current f → f ∈ e :: tail ∨ priority inst f < priority inst e) :
    trace inst p batch := by
  induction batch generalizing p with
  | nil => trivial
  | cons e tail ih =>
    obtain ⟨eligible, gap⟩ := residual [] e tail rfl
    obtain ⟨head_higher, tail_sorted⟩ := List.pairwise_cons.mp sorted
    refine ⟨eligible, ?_, ih (contract p [e]) tail_sorted ?_⟩
    · intro f hf
      rcases gap f hf with members | below
      · rcases List.mem_cons.mp members with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (head_higher _ ht)
      · exact Or.inr (Or.inl below)
    · intro pre next remaining heq
      simpa using residual (e :: pre) next remaining
        (congrArg (List.cons e) heq)

end FSAAnnealingVerified
