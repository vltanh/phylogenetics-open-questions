module

public import FixedLeafSymmetry.Arc

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

abbrev Pair (G : Net n) := ↥G.insertions

namespace Pair

variable (p : Pair G)

def a := p.val.1.1
def b := p.val.1.2
def c := p.val.2.1
def d := p.val.2.2

theorem pos1 : 0 < G.w p.a p.b := ((mem_insertions _).mp p.property).1
theorem pos2 : 0 < G.w p.c p.d := ((mem_insertions _).mp p.property).2.1

theorem diff : (p.a,p.b) ≠ (p.c,p.d) := ((mem_insertions _).mp p.property).2.2.1

theorem levels : G.height p.a ≤ G.height p.c := ((mem_insertions _).mp p.property).2.2.2

def remain (x y : G.V) := G.w x y -
  (point p.a x * point p.b y + point p.c x * point p.d y)

theorem restore (x y : G.V) : p.remain x y +
    (point p.a x * point p.b y + point p.c x * point p.d y) = G.w x y := by
  apply Nat.sub_add_cancel
  have h₁ := p.pos1
  have h₂ := p.pos2
  have hn := p.diff
  unfold point
  split_ifs <;> simp_all <;> grind

def kind (G : Net n) : Extra G.V → Kind n
  | .inl x => G.K x
  | .inr true => .tree
  | .inr false => .ret

def w : Extra G.V → Extra G.V → ℕ
  | .inl x, .inl y => p.remain x y
  | .inl x, .inr true => point p.a x
  | .inl x, .inr false => point p.c x
  | .inr true, .inl y => point p.b y
  | .inr false, .inl y => point p.d y
  | .inr true, .inr false => 1
  | _, _ => 0

def height : Extra G.V → ℕ
  | .inl x => 3 * G.height x
  | .inr true => 3 * G.height p.a + 1
  | .inr false => 3 * G.height p.c + 2

theorem row (x : Extra G.V) : ∑ y, p.w x y = (kind G x).out := by
  rw [sum_extra]
  rcases x with x|(_|_)
  · change (∑ y, p.remain x y) + (point p.a x + point p.c x) = (G.K x).out
    have h := sum_congr (s₁ := univ) rfl fun y _ => p.restore x y
    simpa only [sum_add_distrib, ← mul_sum, sum_point, mul_one, G.row] using h
  · simp [w, old, fork, merge, kind, Kind.out]
  simp [w, old, fork, merge, kind, Kind.out]

theorem col (y : Extra G.V) : ∑ x, p.w x y = (kind G y).inn := by
  rw [sum_extra]
  rcases y with y|(_|_)
  · change (∑ x, p.remain x y) + (point p.b y + point p.d y) = (G.K y).inn
    have h := sum_congr (s₁ := univ) rfl fun x _ => p.restore x y
    simpa only [sum_add_distrib, ← sum_mul, sum_point, one_mul, G.col] using h
  · simp [w, old, fork, merge, kind, Kind.inn]
  simp [w, old, fork, merge, kind, Kind.inn]

theorem climb (x y : Extra G.V) (h : 0 < p.w x y) : p.height x < p.height y := by
  have h₁ := G.climbs p.pos1
  have h₂ := G.climbs p.pos2
  have h₃ := p.levels
  rcases x with x|(_|_) <;> rcases y with y|(_|_) <;> simp [w, point, height] at h ⊢
  · have := G.climbs (h.trans_le (Nat.sub_le _ _))
    omega
  all_goals grind

theorem extern (G : Net n) {k : Kind n} (h : ∃! x, G.K x = k)
    (ht : .tree ≠ k) (hr : .ret ≠ k) : ∃! x, kind G x = k := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨old x, hx, ?_⟩
  rintro (y|(_|_)) hy
  · exact congrArg old (hu _ hy)
  · exact (hr hy).elim
  exact (ht hy).elim

/-- Subdivide distinct arcs and add a directed cross arc in increasing order of
the heights of their tails. -/
def step : Net n where
  V := Extra G.V
  K := kind G
  w := p.w
  row := p.row
  col := p.col
  stem := extern G G.stem (by simp) (by simp)
  leaves i := extern G (G.leaves i) (by simp) (by simp)
  acyclic := ⟨p.height, p.climb⟩

theorem step_simple (h : G.Simple) : p.step.Simple := by
  change ∀ x y : Extra G.V, p.w x y ≤ 1
  rintro (x|(_|_)) (y|(_|_)) <;> simp [w, point]
  · exact (Nat.sub_le _ _).trans (h _ _)
  all_goals split <;> omega

theorem rank : p.step.rank = G.rank + 1 := by
  have h : Fintype.card p.step.V = Fintype.card G.V + 2 := by
    change Fintype.card (G.V ⊕ Bool) = _
    simp
  rw [G.sizes.1, p.step.sizes.1] at h
  omega

theorem mark {H : Net n} (e : p.step.Iso H) : (e.f fork, e.f merge) ∈ H.incoming := by
  rw [mem_incoming]
  exact ⟨lt_of_lt_of_eq (show 0 < p.step.w fork merge from Nat.one_pos) (e.arc _ _).symm,
    e.kind merge⟩

end Pair

end Net

end
end FixedLeafSymmetry
