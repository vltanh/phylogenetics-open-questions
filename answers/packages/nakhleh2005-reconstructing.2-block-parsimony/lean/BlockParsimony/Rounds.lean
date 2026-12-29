module

public import BlockParsimony.Goals

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

theorem cheapest {V A I C R : Type} [Nonempty A] [Fintype I] [Fintype C]
    [Nonempty R] {g : Net V} {vs : List V} {p : Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (X : V → I → A) :
    ∃ s Y, (∃ r, simultaneous g p vs fixed w X r s Y) ∧
      ∀ r t Z, pinned p fixed r X Z →
        energy g (distance w) vs.toFinset s Y ≤ energy g (distance w) vs.toFinset t Z := by
  choose s Y hit using fun r => solve_shift ho hs w fixed r X
  let fee (r : R) := energy g (distance w) vs.toFinset (s r) (Y r)
  obtain ⟨j,hj⟩ := attain fee
  refine ⟨s j,Y j,⟨j,hit j⟩,?_⟩
  intro r t Z pin
  refine (hj.le.trans (mn_le fee r)).trans ?_
  dsimp only [fee]
  rw [←regroup _ (p.zone r) _ _ t,←regroup _ (p.zone r) _ _ (s r)]
  exact sum_le_sum fun c _ => exact_shift ho hs w (hit r) c t Z pin

theorem shrink {a e f z d : ℕ} (hd : 0 < d)
    (h : d * (2*a+1) * z ≤ d * (2*a+1) * f + d * (e+f)) :
    (2*a+1) * (a*z - (a+1)*f) ≤ a*e - (a+1)*f := by
  have bound : (2*a+1) * z ≤ (2*a+1) * f + (e+f) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_add,←mul_assoc,←mul_assoc]
    exact h
  rw [Nat.mul_sub]
  have le : (2*a+1) * (a*z) + (a+1)*f ≤ (2*a+1) * ((a+1)*f) + a*e :=
    by nlinarith [Nat.mul_le_mul_left a bound]
  omega

theorem early {a f i : ℕ} (e : ℕ → ℕ)
    (steps : ∀ j < i, (2*a+1) * (a*e (j+1) - (a+1)*f) ≤ a*e j - (a+1)*f)
    (stop : a*e 0 < (2*a+1)^i) : a*e i ≤ (a+1)*f := by
  have inv : ∀ j ≤ i, (2*a+1)^j * (a*e j - (a+1)*f) ≤ a*e 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro h
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (steps j h)).trans (ih (by omega))
  by_contra! h
  have lower : 1 ≤ a*e i - (a+1)*f := by omega
  have low := Nat.mul_le_mul_left ((2*a+1)^i) lower
  rw [Nat.mul_one] at low
  exact (low.trans (inv i le_rfl)).not_gt stop

theorem capped_run {V A I C R B : Type} [Nonempty A] [Fintype I]
    [Fintype R] [Fintype B] {g : Net V} {vs : List V} {p : Plan V R C}
    {fixed : V → Prop} {P : Partition V B} {k : ℕ}
    (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (a i : ℕ) (hh : Fintype.card R = scale k * (2*a+1)) (w : I → ℕ)
    (s : ℕ → Switch V) (X : ℕ → V → I → A)
    (stay : ∀ j < i, agrees fixed (X j) (X (j+1)))
    (best : ∀ j < i, ∀ r t Z, pinned p fixed r (X j) Z →
      energy g (distance w) vs.toFinset (s (j+1)) (X (j+1)) ≤
        energy g (distance w) vs.toFinset t Z)
    (stop : a * energy g (distance w) vs.toFinset (s 0) (X 0) < (2*a+1)^i) :
    agrees fixed (X 0) (X i) ∧
      a * energy g (distance w) vs.toFinset (s i) (X i) ≤
        (a+1) * BlockOpt g (distance w) vs.toFinset fixed (X 0) := by
  have preserved (j : ℕ) (hj : j ≤ i) : agrees fixed (X 0) (X j) := by
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      exact fun v hv => (ih (by omega) v hv).trans (stay j hj v hv)
  refine ⟨preserved i le_rfl,?_⟩
  unfold BlockOpt
  obtain ⟨t,ht⟩ := attain fun t => mn fun y =>
    energy g (distance w) vs.toFinset t (patch fixed (X 0) y)
  obtain ⟨y,hy⟩ := attain fun y =>
    energy g (distance w) vs.toFinset t (patch fixed (X 0) y)
  rw [←ht,←hy]
  let e j := energy g (distance w) vs.toFinset (s j) (X j)
  let Y := patch fixed (X 0) y
  refine early e ?_ stop
  intro j hj
  have ok : agrees fixed (X j) Y := by
    intro v hv
    simp [Y,patch,hv,preserved j hj.le v hv]
  have next : Fintype.card R * e (j+1) ≤
      ∑ r, energy g (distance w) vs.toFinset t (patch (p.pin r) (X j) Y) := by
    simpa [e] using
      sum_le_sum (s:=univ) (fun r _ => best j hj r t _ (pinned_patch p r ok))
  have h := next.trans (H.mean hs w (s j) t (X j) Y ok)
  rw [hh] at h
  exact shrink (d:=scale k) (by unfold scale widthLoss;omega) h

end
end BlockParsimony
