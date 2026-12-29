module

public import FixedLeafSymmetry.Growth

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Seed

def initialKind : Fin 6 → Kind 1 := ![.root, .tree, .tree, .ret, .ret, .leaf 0]

def initialArc : Fin 6 → Fin 6 → ℕ :=
  ![![0,1,0,0,0,0], ![0,0,1,1,0,0], ![0,0,0,1,1,0],
    ![0,0,0,0,1,0], ![0,0,0,0,0,1], ![0,0,0,0,0,0]]

/-- The one-leaf, rank-two network. -/
def initial : Net 1 where
  V := Fin 6
  K := initialKind
  w := initialArc
  row := by intro x; fin_cases x <;> simp [Fin.sum_univ_succ, initialArc, initialKind, Kind.out]
  col := by intro x; fin_cases x <;> simp [Fin.sum_univ_succ, initialArc, initialKind, Kind.inn]
  stem := by
    refine ⟨0, rfl, ?_⟩
    intro x
    fin_cases x <;> decide
  leaves i := by
    fin_cases i
    refine ⟨5, rfl, ?_⟩
    intro x
    fin_cases x <;> decide
  acyclic := ⟨Fin.val, by decide⟩

theorem start : initial.Simple ∧ initial.rank = 2 := by
  constructor
  · change ∀ x y, initialArc x y ≤ 1
    decide
  have h := initial.sizes.1
  change Fintype.card (Fin 6) = _ at h
  rw [Fintype.card_fin] at h
  omega

def shift : Kind n → Kind (n+1)
  | .root => .root
  | .leaf i => .leaf i.succ
  | .tree => .tree
  | .ret => .ret

open Net

variable (G : Net n) (s : G.V)

def shape : Extra G.V → Kind (n+1)
  | .inl x => shift (G.K x)
  | .inr true => .tree
  | .inr false => .leaf 0

def matrix : Extra G.V → Extra G.V → ℕ
  | .inl x, .inl y => if s = x then 0 else G.w x y
  | .inl x, .inr true => point s x
  | .inr true, .inl y => G.w s y
  | .inr true, .inr false => 1
  | _, _ => 0

theorem row (hs : G.K s = .root) (x : Extra G.V) :
    ∑ y, matrix G s x y = (shape G x).out := by
  rw [sum_extra]
  rcases x with x|(_|_)
  · by_cases hx : s = x
    · subst x
      simp [matrix, shape, old, fork, merge, hs, shift, Kind.out]
    simp [matrix, shape, old, fork, merge, hx, point_ne hx, G.row]
    cases G.K x <;> rfl
  · simp [matrix, shape, Kind.out]
  simp [matrix, shape, old, fork, merge, G.row, hs, Kind.out]

theorem col (y : Extra G.V) : ∑ x, matrix G s x y = (shape G y).inn := by
  rw [sum_extra]
  rcases y with y|(_|_)
  · have h : ∑ x, ((if s = x then 0 else G.w x y) + (if s = x then G.w x y else 0)) =
        (G.K y).inn := by
      rw [← G.col]
      exact sum_congr rfl fun x _ => by split <;> simp
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte] at h
    simp only [matrix, old, fork, merge, add_zero, shape, h]
    cases G.K y <;> rfl
  · simp [matrix, shape, old, fork, merge, Kind.inn]
  simp [matrix, shape, old, fork, merge, Kind.inn]

def level : Extra G.V → ℕ
  | .inl x => if s = x then 0 else G.height x + 2
  | .inr true => 1
  | .inr false => 2

theorem climb (hs : G.K s = .root) (x y : Extra G.V)
    (h : 0 < matrix G s x y) : level G s x < level G s y := by
  have hz (x) : G.w x s = 0 := Nat.eq_zero_of_le_zero (by
    simpa [hs, Kind.inn] using G.w_le_col x s)
  rcases x with x|(_|_) <;> rcases y with y|(_|_) <;> simp [matrix, level, point] at h ⊢
  · by_cases hx : s = x
    · simp [hx] at h
    by_cases hy : s = y
    · subst y; simp [hz] at h
    simpa [hx, hy] using G.climbs (show 0 < G.w x y by simpa [hx] using h)
  all_goals grind

theorem add (hs : G.K s = .root) (h : G.Simple) :
    ∃ H : Net (n+1), H.Simple ∧ H.rank = G.rank := by
  have root (x) : shift (G.K x) = .root ↔ G.K x = .root := by cases G.K x <;> simp [shift]
  have lab (x) (i : Fin n) : shift (G.K x) = .leaf i.succ ↔ G.K x = .leaf i := by
    cases G.K x <;> simp [shift]
  let H : Net (n+1) := {
    V := Extra G.V
    K := shape G
    w := matrix G s
    row := row G s hs
    col := col G s
    stem := by
      refine ⟨old s, (root _).mpr hs, ?_⟩
      rintro (x|(_|_)) hx
      · exact congrArg old (G.stem.unique ((root _).mp hx) hs)
      all_goals contradiction
    leaves := by
      intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨merge, rfl, ?_⟩
        rintro (x|(_|_)) hx
        · change shift (G.K x) = .leaf 0 at hx
          cases hK : G.K x <;> simp [hK, shift] at hx
        · rfl
        contradiction
      | succ i =>
        obtain ⟨x, hx, hu⟩ := G.leaves i
        refine ⟨old x, (lab x i).mpr hx, ?_⟩
        rintro (y|(_|_)) hy
        · exact congrArg old (hu y ((lab y i).mp hy))
        all_goals simp [shape, Ne.symm (Fin.succ_ne_zero i)] at hy
    acyclic := ⟨level G s, climb G s hs⟩ }
  refine ⟨H, ?_, ?_⟩
  · change ∀ x y : Extra G.V, matrix G s x y ≤ 1
    rintro (x|(_|_)) (y|(_|_)) <;> simp [matrix, point]
    all_goals first | exact h _ _ | split <;> first | exact h _ _ | omega
  have hsiz : Fintype.card H.V = Fintype.card G.V + 2 := by
    change Fintype.card (G.V ⊕ Bool) = _
    simp
  rw [H.sizes.1, G.sizes.1] at hsiz
  omega

theorem build (n : ℕ) : ∃ G : Net (n+1), G.Simple ∧ G.rank = 2 := by
  induction n with
  | zero => exact ⟨initial, start⟩
  | succ n ih =>
    obtain ⟨G, hg, hr⟩ := ih
    obtain ⟨s, hs, _⟩ := G.stem
    obtain ⟨H, hh, he⟩ := add G s hs hg
    exact ⟨H, hh, he.trans hr⟩

end Seed

/-- `lem:positive` -/
theorem Proof.weight_pos (hn : 0 < n) (hr : 2 ≤ r) : 0 < weight n r := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨G, h, h₂⟩ := Seed.build n
    obtain ⟨e⟩ := Tier.rep_iso G h₂
    rw [weight_eq]
    exact lt_of_lt_of_le (Net.mass_pos (e.simple_iff.mp h))
      (single_le_sum (f := fun x => x.rep.mass) (fun x _ => x.rep.mass_nonneg)
        (mem_univ (Tier.ofNet G h₂)))
  | succ r hr ih =>
    have hm : 1 < (arcCount n r : ℝ) := by exact_mod_cast (show 1 < arcCount n r by
      unfold arcCount; omega)
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (growth n r)) (by positivity)

end
end FixedLeafSymmetry
