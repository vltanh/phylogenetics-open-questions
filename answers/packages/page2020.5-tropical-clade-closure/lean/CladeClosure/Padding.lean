import CladeClosure.Strictness

namespace CladeClosure

variable {R I : Type*} [Fintype R] [Fintype I] [Nonempty I] [DecidableEq I]

theorem sparse_bounded_witness (A B : R → I → Option ℤ) (W : ℤ) (hW : 0 ≤ W)
    (hA : ∀ r j a, A r j = some a → |a| ≤ W)
    (hB : ∀ r j b, B r j = some b → |b| ≤ W)
    (x : I → ℝ) (hx : SparseMatrix A B x) :
    ∃ y, SparseMatrix A B y ∧ ∀ j, 0 ≤ y j ∧
      y j ≤ (paddingBound (Fintype.card I) (Fintype.card R) W : ℝ) := by
  classical
  choose σ b hb hineq using hx
  let E := sparseEdge A σ
  let w := sparseWeight A b
  let p : Sum I R → ℝ := Sum.elim x (fun r => x (σ r) + (b r : ℝ))
  have hp : EdgePotential E (fun a b => (w a b : ℝ)) p := by
    intro a c hac
    cases a with
    | inl j =>
      cases c with
      | inl k => exact False.elim hac
      | inr r =>
        obtain ⟨z, hz⟩ := hac
        have hi := hineq r j z hz
        change (((A r j).getD 0 : ℤ) : ℝ) ≤ x (σ r) + (b r : ℝ) - x j
        rw [hz]
        simp only [Option.getD_some]
        linarith
    | inr r =>
      cases c with
      | inr s => exact False.elim hac
      | inl j =>
        change σ r = j at hac
        subst j
        change ((-b r : ℤ) : ℝ) ≤ x (σ r) - (x (σ r) + (b r : ℝ))
        push_cast
        linarith
  have hw : ∀ a c, E a c → (w a c : ℝ) ≤ (W : ℝ) := by
    intro a c hac
    cases a with
    | inl j =>
      cases c with
      | inl k => exact False.elim hac
      | inr r =>
        obtain ⟨z, hz⟩ := hac
        have hi : z ≤ W := (le_abs_self z).trans (hA r j z hz)
        change (((A r j).getD 0 : ℤ) : ℝ) ≤ (W : ℝ)
        rw [hz]
        simpa using (show (z : ℝ) ≤ (W : ℝ) by exact_mod_cast hi)
    | inr r =>
      cases c with
      | inr s => exact False.elim hac
      | inl j =>
        have hi : -b r ≤ W := (neg_le_abs (b r)).trans (hB r (σ r) (b r) (hb r))
        change ((-b r : ℤ) : ℝ) ≤ (W : ℝ)
        exact_mod_cast hi
  let y := pathPotential E (fun a b => (w a b : ℝ))
  have hy : EdgePotential E (fun a b => (w a b : ℝ)) y :=
    path_potential_edge E _ (potential_no_positive_cycles E _ p hp)
  refine ⟨fun j => y (.inl j), ?_, ?_⟩
  · intro r
    refine ⟨σ r, b r, hb r, ?_⟩
    intro j a ha
    have hl := hy (.inl j) (.inr r) ⟨a, ha⟩
    have hr := hy (.inr r) (.inl (σ r)) rfl
    change (((A r j).getD 0 : ℤ) : ℝ) ≤ y (.inr r) - y (.inl j) at hl
    change ((-b r : ℤ) : ℝ) ≤ y (.inl (σ r)) - y (.inr r) at hr
    rw [ha] at hl
    simp only [Option.getD_some] at hl
    push_cast at hr
    linarith
  · intro j
    have hWreal : 0 ≤ (W : ℝ) := by exact_mod_cast hW
    have hbounds := path_potential_bounds E (fun a b => (w a b : ℝ)) (W : ℝ) hWreal hw (.inl j)
    refine ⟨hbounds.1, ?_⟩
    have hupper := hbounds.2
    change y (.inl j) ≤ ((Fintype.card (Sum I R) : ℝ) - 1) * (W : ℝ) at hupper
    simp only [Fintype.card_sum, Nat.cast_add] at hupper
    unfold paddingBound
    push_cast
    nlinarith [hupper]

theorem padded_forces_span (A B : R → I → Option ℤ) (K M : ℤ) (hM : 0 < M)
    (x : I → ℝ)
    (hx : MatrixMargin (fun r j => (paddedA A M r j : ℝ))
      (fun r j => (paddedB B K M r j : ℝ)) 0 x) :
    ∀ k l, x k ≤ x l + (K : ℝ) := by
  classical
  obtain ⟨k₀, hk₀⟩ := finiteMax_attained x
  have hmax : ∀ j, x j ≤ x k₀ := by
    intro j
    have h := le_finiteMax x j
    simpa only [hk₀] using h
  have hall : ∀ l, x k₀ ≤ x l + (K : ℝ) := by
    intro l
    by_contra hn
    have hlt : x l + (K : ℝ) < x k₀ := lt_of_not_ge hn
    let r : Sum R (I × I) := .inr (k₀, l)
    have ha : x k₀ ≤ rowMax (fun r j => (paddedA A M r j : ℝ)) x r := by
      simpa [r, paddedA, rowMax] using
        le_finiteMax (fun j => x j + (paddedA A M r j : ℝ)) k₀
    have hab := hx r
    have hb : rowMax (fun r j => (paddedB B K M r j : ℝ)) x r < x k₀ := by
      apply (finiteMax_lt_iff _ _).mpr
      intro j
      by_cases hj : j = l
      · subst j
        simpa [r, paddedB] using hlt
      · have hm := hmax j
        have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
        simp only [r, paddedB, if_neg hj, Int.cast_neg]
        linarith
    exact (ha.trans (by simpa only [add_zero] using hab)).not_gt hb
  intro k l
  exact (hmax k).trans (hall l)

theorem finite_padding_equivalence (A B : R → I → Option ℤ) (W M : ℤ)
    (hW : 0 ≤ W)
    (hA : ∀ r j a, A r j = some a → |a| ≤ W)
    (hB : ∀ r j b, B r j = some b → |b| ≤ W)
    (hrows : ∀ r, ∃ j b, B r j = some b)
    (hM : paddingBound (Fintype.card I) (Fintype.card R) W + W < M) :
    (∃ x, SparseMatrix A B x) ↔
      ∃ x, MatrixMargin (fun r j => (paddedA A M r j : ℝ))
        (fun r j => (paddedB B (paddingBound (Fintype.card I) (Fintype.card R) W) M r j : ℝ)) 0 x := by
  classical
  let K := paddingBound (Fintype.card I) (Fintype.card R) W
  have hK : 0 ≤ K := by dsimp [K, paddingBound]; positivity
  have hMr : (K : ℝ) + (W : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hWr : 0 ≤ (W : ℝ) := by exact_mod_cast hW
  have hKr : 0 ≤ (K : ℝ) := by exact_mod_cast hK
  have hMpos : 0 < M := by omega
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hbound⟩ := sparse_bounded_witness A B W hW hA hB x hx
    refine ⟨y, ?_⟩
    intro r
    cases r with
    | inl r =>
      obtain ⟨j, b, hb, hi⟩ := hy r
      have hbr : -(W : ℝ) ≤ (b : ℝ) := by
        have hbz : -W ≤ b := (abs_le.mp (hB r j b hb)).1
        exact_mod_cast hbz
      have hright : y j + (b : ℝ) ≤ rowMax (fun r j => (paddedB B K M r j : ℝ)) y (.inl r) := by
        simpa only [rowMax, paddedB, hb, Option.getD_some] using
          le_finiteMax (fun j => y j + (paddedB B K M (.inl r) j : ℝ)) j
      have hleft : rowMax (fun r j => (paddedA A M r j : ℝ)) y (.inl r) ≤ y j + (b : ℝ) := by
        apply finiteMax_le
        intro k
        cases hk : A r k with
        | none =>
          have hkB := (hbound k).2
          have hjB := (hbound j).1
          simp only [paddedA, hk, Option.getD_none, Int.cast_neg]
          change y k ≤ (K : ℝ) at hkB
          linarith
        | some a =>
          simpa [paddedA, hk] using hi k a hk
      simpa only [add_zero] using hleft.trans hright
    | inr p =>
      have hright : y p.2 + (K : ℝ) ≤ rowMax (fun r j => (paddedB B K M r j : ℝ)) y (.inr p) := by
        simpa [rowMax, paddedB] using
          le_finiteMax (fun j => y j + (paddedB B K M (.inr p) j : ℝ)) p.2
      have hleft : rowMax (fun r j => (paddedA A M r j : ℝ)) y (.inr p) ≤ y p.2 + (K : ℝ) := by
        apply finiteMax_le
        intro j
        have hj := (hbound j).2
        have hp := (hbound p.2).1
        change y j ≤ (K : ℝ) at hj
        by_cases heq : j = p.1
        · simp only [paddedA, if_pos heq, Int.cast_zero, add_zero]
          linarith
        · simp only [paddedA, if_neg heq, Int.cast_neg]
          linarith
      simpa only [add_zero] using hleft.trans hright
  · rintro ⟨x, hx⟩
    have hspan := padded_forces_span A B K M hMpos x hx
    refine ⟨x, fun r => ?_⟩
    obtain ⟨j, hj⟩ := finiteMax_attained
      (fun j => x j + (paddedB B K M (.inl r) j : ℝ))
    have hjsome : ∃ b, B r j = some b := by
      cases hjB : B r j with
      | some b => exact ⟨b, rfl⟩
      | none =>
        obtain ⟨t, b, htb⟩ := hrows r
        have ht := le_finiteMax
          (fun j => x j + (paddedB B K M (.inl r) j : ℝ)) t
        have hsp := hspan j t
        have hbr : -(W : ℝ) ≤ (b : ℝ) := by
          have hbz := (abs_le.mp (hB r t b htb)).1
          exact_mod_cast hbz
        rw [hj] at ht
        simp only [paddedB, hjB, htb, Option.getD_some, Option.getD_none, Int.cast_neg] at ht
        linarith
    obtain ⟨b, hb⟩ := hjsome
    refine ⟨j, b, hb, ?_⟩
    intro k a ha
    have hleft : x k + (a : ℝ) ≤ rowMax (fun r j => (paddedA A M r j : ℝ)) x (.inl r) := by
      simpa only [rowMax, paddedA, ha, Option.getD_some] using
        le_finiteMax (fun k => x k + (paddedA A M (.inl r) k : ℝ)) k
    have hrow := hx (.inl r)
    change rowMax (fun r j => (paddedB B K M r j : ℝ)) x (.inl r) =
      x j + (paddedB B K M (.inl r) j : ℝ) at hj
    rw [hj] at hrow
    exact hleft.trans (by simpa only [add_zero, paddedB, hb, Option.getD_some] using hrow)

end CladeClosure
