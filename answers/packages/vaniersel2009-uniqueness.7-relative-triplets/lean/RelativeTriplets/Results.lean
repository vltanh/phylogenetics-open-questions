module

public import RelativeTriplets.Defs

@[expose] public section

namespace RelativeTriplets
open Finset
open scoped Classical BigOperators

/-- Replacing a subtree by its state preserves the state of the surrounding piece. -/
theorem piece_composition {s h : ℕ} (A : Automaton s) (marks : ℕ → Fin 4)
    (trees : Fin h → Term) (piece : Piece h) :
    A.run marks (piece.plug trees) = piece.run A marks (fun i => A.run marks (trees i)) := by
  induction piece with
  | slot => rfl
  | leaf => rfl
  | up _ _ ih => simp [Piece.plug, Piece.run, Automaton.run, ih]
  | fork _ _ _ ihl ihr => simp [Piece.plug, Piece.run, Automaton.run, ihl, ihr]

/-- The marked transition type has the same effect on equal vectors of lower states. -/
theorem marked_replacement {s h : ℕ} (A : Automaton s) (piece : Piece h)
    (x y : ℕ) (i : Fin 3) (before after : Fin h → Fin s)
    (ht : piece.markedType A x = piece.markedType A y) (hs : before = after) :
    piece.run A (fun id => if id = x then i.succ else 0) before =
      piece.run A (fun id => if id = y then i.succ else 0) after := by
  rw [hs]
  exact congrFun (congrFun ht i) after

/-- The type alphabet has bounded size for pieces with at most two holes. -/
theorem marked_type_bound (s h : ℕ) (hs : 0 < s) (hh : h ≤ 2) :
    Fintype.card (MarkedType s h) ≤ s ^ (3 * max 1 (s ^ 2)) := by
  simp only [MarkedType, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm (s ^ h) 3]
  exact Nat.pow_le_pow_right hs (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_right hs hh).trans (le_max_right _ _)))

/-- A nonzero dot-product character sums to zero on all copy indices. -/
theorem sampler_orthogonality (p : ℕ) [Fact p.Prime] (a : ZMod p) (x : Vec p)
    (ha : a ≠ 0) (hx : x ≠ 0) :
    (∑ y : Vec p, ZMod.stdAddChar (a * ∑ j, x j * y j)) = 0 := by
  let lin : Vec p →+ ZMod p := {
    toFun := fun y => a * ∑ j, x j * y j
    map_zero' := by simp
    map_add' := by
      intro y z
      change a * (∑ j, x j * (y j + z j)) = a * _ + a * _
      simp only [mul_add, sum_add_distrib]
  }
  let char := (ZMod.stdAddChar : AddChar (ZMod p) ℂ).compAddMonoidHom lin
  have nontrivial : char ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, x j ≠ 0 := by
      by_contra! hn
      exact hx (funext hn)
    have shift : (ZMod.stdAddChar : AddChar (ZMod p) ℂ).mulShift (a * x j) = 1 := by
      apply DFunLike.ext
      intro z
      let y : Vec p := Pi.single j z
      have hval : char y = (1 : AddChar (Vec p) ℂ) y :=
        DFunLike.congr_fun h y
      have eq : ZMod.stdAddChar (a * ∑ i, x i * y i) = 1 := hval
      have dot : (∑ i, x i * y i) = x j * z := by
        calc
          _ = ∑ i : Fin 4, if i = j then x i * z else 0 := by
            apply sum_congr rfl
            intro i _
            by_cases hij : i = j
            · subst i
              simp [y]
            · simp [y, hij]
          _ = _ := by simp
      change ZMod.stdAddChar ((a * x j) * z) = 1
      simpa only [dot, mul_assoc] using eq
    exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero ha hj) shift
  exact AddChar.sum_eq_zero_of_ne_one nontrivial

/-- Distinct sampler rows have zero complex inner product. -/
theorem sampler_rows (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (x x' : Vec p) :
    (∑ y : Vec p, ZMod.stdAddChar (a * ∑ j, x j * y j) *
      ZMod.stdAddChar (-(a * ∑ j, x' j * y j))) =
        if x = x' then (p : ℂ)^4 else 0 := by
  have difference :
      (∑ y : Vec p, ZMod.stdAddChar (a * ∑ j, x j * y j) *
          ZMod.stdAddChar (-(a * ∑ j, x' j * y j))) =
        ∑ y : Vec p, ZMod.stdAddChar (a * ∑ j, (x-x') j * y j) := by
    apply sum_congr rfl
    intro y _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change a * (∑ j, x j * y j) + -(a * (∑ j, x' j * y j)) =
      a * (∑ j : Fin 4, (x j-x' j)*y j)
    simp only [sub_mul, sum_sub_distrib, mul_sub]
    rw [sub_eq_add_neg]
  rw [difference]
  split_ifs with h
  · subst x'
    simp [ZMod.card]
  · exact sampler_orthogonality p a (x-x') ha (sub_ne_zero.mpr h)

/-- Rounding the accepted residue count changes its density by at most one over the prime. -/
theorem sampler_rounding (p : ℕ) (hp : 0 < p) (w : ℝ) (hw : 0 ≤ w) :
    |(⌊(p : ℝ) * w⌋₊ : ℝ) / p - w| ≤ 1 / p := by
  have ppos : (0 : ℝ) < p := by exact_mod_cast hp
  have lo := Nat.floor_le (mul_nonneg ppos.le hw)
  have hi := Nat.lt_floor_add_one ((p : ℝ) * w)
  have le : (⌊(p : ℝ) * w⌋₊ : ℝ) / p ≤ w := by
    exact (div_le_iff₀ ppos).2 (by simpa [mul_comm] using lo)
  rw [abs_of_nonpos (sub_nonpos.mpr le), neg_sub]
  apply (le_div_iff₀ ppos).2
  rw [sub_mul, div_mul_cancel₀ _ ppos.ne']
  linarith only [hi]

/-- The normalized discrepancy is controlled by the unnormalized score and size errors. -/
theorem normalized_sampler (A B S W e : ℝ) (he : 0 < e ∧ e < 1)
    (hw : 1 ≤ W) (hs : 0 ≤ S ∧ S ≤ W)
    (hscore : |A-S| ≤ e/8) (hsize : |B-W| ≤ e/50) :
    0 < B ∧ |A/B-S/W| < e := by
  have wp : 0 < W := by linarith only [hw]
  have lower := (abs_le.mp hsize).1
  have bp : 0 < B := by linarith only [hw,lower,he.2]
  have fraction : 0 ≤ S/W ∧ S/W ≤ 1 :=
    ⟨div_nonneg hs.1 wp.le, (div_le_one wp).2 hs.2⟩
  have algebra : A/B-S/W = ((A-S)+(S/W)*(W-B))/B := by
    field_simp
    ring
  have upper : |(A-S)+(S/W)*(W-B)| ≤ e/8+e/50 := by
    calc
      _ ≤ |A-S|+|S/W*(W-B)| := abs_add_le ..
      _ ≤ e/8+e/50 := by
        rw [abs_mul, abs_of_nonneg fraction.1, abs_sub_comm W B]
        exact add_le_add hscore
          ((mul_le_mul_of_nonneg_right fraction.2 (abs_nonneg _)).trans (by simpa using hsize))
  refine ⟨bp, ?_⟩
  rw [algebra, abs_div, abs_of_pos bp]
  apply (div_lt_iff₀ bp).2
  nlinarith only [upper, hw, lower, he.1, he.2,
    mul_nonneg he.1.le (show 0 ≤ B-(1-e/50) by linarith only [hw,lower]),
    mul_nonneg he.1.le (show 0 ≤ 1-e by linarith only [he.2])]

/-- A positive separation from the limiting fraction leaves room for a nonzero gap error. -/
theorem relative_gap (tau rho : ℝ) (ht : 0 ≤ tau) (hr : tau < rho) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ tau+e < rho*(1-e) := by
  have rp : 0 < rho := lt_of_le_of_lt ht hr
  have d : 0 < 2*(rho+1) := by positivity
  let e := (rho-tau)/(2*(rho+1))
  have ep : 0 < e := div_pos (sub_pos.mpr hr) d
  have eq : e * (2*(rho+1)) = rho-tau := div_mul_cancel₀ _ d.ne'
  refine ⟨e, ep, ?_, ?_⟩
  · apply (div_lt_iff₀ d).2
    linarith only [ht,rp]
  · linarith only [eq, hr]

end RelativeTriplets
