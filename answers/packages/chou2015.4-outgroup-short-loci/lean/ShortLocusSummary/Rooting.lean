module

public import ShortLocusSummary.Defs

@[expose] public section

open scoped BigOperators

namespace ShortLocusSummary

private abbrev RootedState := Bool × (Fin 6 → Bool)
private abbrev UnrootedState := Bool × (Fin 5 → Bool)

private def splitState (u : UnrootedState × Bool) : RootedState :=
  (parity (parity u.1.1 (u.1.2 4)) u.2,
    fun e => if e = 5 then u.2
      else if e = 3 then parity (u.1.2 3) u.2
      else u.1.2 (Fin.ofNat 5 e.val))

private def mergeState (r : RootedState) : UnrootedState × Bool :=
  ((parity (parity r.1 (r.2 5)) (r.2 4),
    fun e => if e = 3 then parity (r.2 3) (r.2 5)
      else r.2 (Fin.castLE (by decide : 5 ≤ 6) e)), r.2 5)

private def rootEquiv : UnrootedState × Bool ≃ RootedState where
  toFun := splitState
  invFun := mergeState
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem same_leaves :
    ∀ u : UnrootedState × Bool, rootedLeafBits (splitState u) = unrootedLeafBits 0 u.1 := by
  decide +kernel

private theorem bit_convolution (p r : ℝ) (b : Bool) :
    (∑ c : Bool, bitMass p (parity b c) * bitMass r c) =
      bitMass (p + r - 2 * p * r) b := by
  cases b <;> simp [bitMass, parity] <;> ring

private theorem flip_add (l r : ℝ) :
    cfnFlip (l + r) = cfnFlip l + cfnFlip r - 2 * cfnFlip l * cfnFlip r := by
  unfold cfnFlip
  rw [show -2 * (l + r) = -2 * l + -2 * r by ring, Real.exp_add]
  ring

private theorem split_weight (a : Fin 6 → ℝ) (u : UnrootedState) (b : Bool) :
    (∏ e : Fin 6, bitMass (a e) ((splitState (u, b)).2 e)) =
      (bitMass (a 0) (u.2 0) * bitMass (a 1) (u.2 1) *
        bitMass (a 2) (u.2 2) * bitMass (a 4) (u.2 4)) *
        (bitMass (a 3) (parity (u.2 3) b) * bitMass (a 5) b) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, splitState, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  norm_num
  change bitMass (a 0) (u.2 0) * (bitMass (a 1) (u.2 1) *
      (bitMass (a 2) (u.2 2) * (bitMass (a 3) (parity (u.2 3) b) *
        (bitMass (a 4) (u.2 4) * bitMass (a 5) b)))) = _
  ring

private theorem merged_weight (a : Fin 6 → ℝ) (u : UnrootedState) (r : ℝ) :
    (∏ e : Fin 5, bitMass (if e = 3 then r else
        a (Fin.castLE (by decide : 5 ≤ 6) e)) (u.2 e)) =
      (bitMass (a 0) (u.2 0) * bitMass (a 1) (u.2 1) *
        bitMass (a 2) (u.2 2) * bitMass (a 4) (u.2 4)) * bitMass r (u.2 3) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  norm_num
  ring

private theorem rooted_site_eq (lengths : Fin 6 → ℝ) (x : Taxon → Bool) :
    rootedSite lengths x =
      unrootedSite 0 (fun e => if e = 3 then cfnFlip (lengths 3 + lengths 5)
        else cfnFlip (lengths (Fin.castLE (by decide : 5 ≤ 6) e))) x := by
  classical
  unfold rootedSite unrootedSite
  let a (e : Fin 6) := cfnFlip (lengths e)
  let present (u : UnrootedState × Bool) :=
    if rootedLeafBits (splitState u) = x
      then (1 / 2 : ℝ) * ∏ e : Fin 6, bitMass (a e) ((splitState u).2 e) else 0
  have hreindex :
      (∑ ω : RootedState, if rootedLeafBits ω = x then
        (1 / 2 : ℝ) * ∏ e : Fin 6, bitMass (a e) (ω.2 e) else 0) =
      ∑ u, present u := by
    symm
    exact Fintype.sum_equiv rootEquiv present _ (fun _ => rfl)
  change (∑ ω : RootedState, if rootedLeafBits ω = x then
      (1 / 2 : ℝ) * ∏ e : Fin 6, bitMass (a e) (ω.2 e) else 0) = _
  rw [hreindex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  unfold present
  simp_rw [same_leaves, split_weight a u]
  by_cases hx : unrootedLeafBits 0 u = x
  · simp only [hx, ite_true]
    rw [merged_weight a u, ← Finset.mul_sum, ← Finset.mul_sum, bit_convolution, flip_add]
  · simp [hx]

/-- Subdivision at the pendant outgroup edge preserves the finite CFN
locus law after adding the two subdivided lengths. -/
theorem rooting_preserves_law
    {L : ℕ} (lengths : Fin 6 → ℝ) (_hpos : ∀ e, 0 ≤ lengths e)
    (x : Locus L) :
    rootedLocus lengths x =
      unrootedLocus 0 (fun e =>
        if e = 3 then cfnFlip (lengths 3 + lengths 5)
        else cfnFlip (lengths (Fin.castLE (by decide : 5 ≤ 6) e))) x := by
  simp_rw [rootedLocus, unrootedLocus, rooted_site_eq]

end ShortLocusSummary
