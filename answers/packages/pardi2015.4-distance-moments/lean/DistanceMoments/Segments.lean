module

public import DistanceMoments.Affine

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}
variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}

open scoped Classical

lemma Cactus.valid.in_at (n : N.valid) (m : f ∈ N.cycle h) :
    N.incident f (N.hybrid h) ↔ f = N.incoming h false ∨ f = N.incoming h true := by
  have t := atCycle_mem (N := N) (h := h) (x := N.hybrid h) (e := f)
  simpa [n.entrySet,m] using t.symm

lemma Cactus.valid.hub_cross (n : N.valid) (g : N.joins f x y) :
    ¬(x = z ↔ y = z) ↔ N.incident f z := by
  refine ⟨?_,fun i c => n.ne g ?_⟩
  · by_cases v : x = z
    · exact fun _ => v ▸ g.left
    by_cases d : y = z
    · exact fun _ => d ▸ g.right
    simp [v,d]
  rcases g.cases i with v|v
  · exact v.symm.trans (c.mp v.symm).symm
  exact (c.mpr v.symm).trans v

lemma Cactus.valid.kept (n : N.valid) (h : H) (u : Bool) :
    N.incoming h u ≠ N.deleted h u := by
  cases u
  · exact n.distinct h
  exact (n.distinct h).symm

lemma Cactus.valid.enter_gap (n : N.valid) (a : N.cycleAt h x) (b : N.cycleAt h y)
    (u : Bool) :
    gap (N.side h u (N.incoming h u)) x y = gap (· = N.hybrid h) x y := by
  have t := n.side (n.entrance h u).1 (n.kept h u)
  let S := N.side h u (N.incoming h u)
  have v := (n.on_cycle a b).iff_of (U := fun z => (S z ↔ z = N.hybrid h)) (by
    intro f c d r g
    have k : ¬(S c ↔ S d) ↔ ¬(c = N.hybrid h ↔ d = N.hybrid h) := by
      rw [n.hub_cross g,n.in_at r,g.through t]
      cases u
      · exact Iff.rfl
      exact or_comm
    tauto)
  change (S x ↔ x = N.hybrid h) ↔ (S y ↔ y = N.hybrid h) at v
  exact if_congr (show (S x ↔ S y) ↔ (x = N.hybrid h ↔ y = N.hybrid h) by tauto) rfl rfl

lemma Cactus.valid.local_split (n : N.valid) (a : N.cycleAt h x) (b : N.cycleAt h y)
    (u : Bool) (L : E → ℝ) :
    N.localLen L h u x y = L (N.incoming h u) * gap (· = N.hybrid h) x y +
      ∑ e ∈ N.spine h, L e * gap (N.side h u e) x y := by
  have v : N.incoming h false ∉ insert (N.incoming h true) (N.spine h) := by
    simp [in_spine,n.distinct]
  have w : N.incoming h true ∉ N.spine h := by simp [in_spine]
  have l : gap (N.side h u (N.deleted h u)) x y = 0 := by simp [gap,Cactus.side]
  rw [localLen,n.decompose,sum_insert v,sum_insert w,← n.enter_gap a b u]
  cases u
  · change gap (N.side h false (N.incoming h true)) x y = 0 at l
    rw [l,mul_zero,zero_add]
  change gap (N.side h true (N.incoming h false)) x y = 0 at l
  rw [l,mul_zero,zero_add]

omit [Fintype E] in
lemma Cactus.spine_keep (m : e ∈ N.spine h) (u : Bool) : e ≠ N.deleted h u := by
  cases u
  · exact (in_spine.mp m).2.2
  exact (in_spine.mp m).2.1

lemma Cactus.valid.toggle (n : N.valid) (m : e ∈ N.spine h)
    (a : N.cycleAt h x) (b : N.cycleAt h y) :
    ((N.side h true e x ↔ N.side h true e y) ↔ (N.side h false e x ↔ N.side h false e y))
    ↔ (x = N.hybrid h ↔ y = N.hybrid h) := by
  let S := N.side h true e
  let T := N.side h false e
  have v := (n.on_cycle a b).iff_of
    (U := fun z => ((S z ↔ T z) ↔ z = N.hybrid h)) (by
      intro f c d r g
      have k : ¬(S c ↔ S d) ↔ f = e ∨ f = N.incoming h false :=
        g.through (n.side (in_spine.mp m).1 (spine_keep m true))
      have l : ¬(T c ↔ T d) ↔ f = e ∨ f = N.incoming h true :=
        g.through (n.side (in_spine.mp m).1 (spine_keep m false))
      have i := (n.hub_cross (z := N.hybrid h) g).trans (n.in_at r)
      have w : ((S c ↔ S d) ↔ (T c ↔ T d)) ↔ (c = N.hybrid h ↔ d = N.hybrid h) := by
        have q := (in_spine.mp m).2
        have d₀ := n.distinct h
        grind
      change ((S c ↔ T c) ↔ c = N.hybrid h) ↔ ((S d ↔ T d) ↔ d = N.hybrid h)
      clear k l i
      grind)
  change ((S x ↔ T x) ↔ x = N.hybrid h) ↔ ((S y ↔ T y) ↔ y = N.hybrid h) at v
  change ((S x ↔ S y) ↔ (T x ↔ T y)) ↔ (x = N.hybrid h ↔ y = N.hybrid h)
  grind

lemma Cactus.valid.delta_zero (n : N.valid) (a : N.cycleAt h x) (b : N.cycleAt h y)
    (v : x ≠ N.hybrid h) (w : y ≠ N.hybrid h) (L : E → ℝ) :
    N.delta L h x y = 0 := by
  rw [delta,n.local_split a b,n.local_split a b,gap_zero (U := (· = N.hybrid h))
    (x := x) (y := y) (by simp [v,w]),mul_zero,mul_zero,sub_eq_zero]
  exact congrArg (_ + ·) (sum_congr rfl (fun e m => congrArg (_ * ·)
    (if_congr ((n.toggle m a b).mpr (by simp [v,w])) rfl rfl)))

def Cactus.shift (N : Cactus X V E H) (L : E → ℝ) (h : H) :=
  L (N.incoming h true) - L (N.incoming h false)

def Cactus.offset (N : Cactus X V E H) (L : E → ℝ) (h : H) (x : V) :=
  N.delta L h (N.hybrid h) x

lemma Cactus.valid.delta_value (n : N.valid) (b : N.cycleAt h y)
    (w : y ≠ N.hybrid h) (L : E → ℝ) :
    N.offset L h y = N.shift L h +
      ∑ e ∈ N.spine h, L e * (2 * gap (N.side h true e) (N.hybrid h) y - 1) := by
  have a := n.hub h
  rw [offset,delta,n.local_split a b,n.local_split a b,gap_one (U := (· = N.hybrid h))
    (x := N.hybrid h) (y := y) (by simp [w]),mul_one,mul_one,add_sub_add_comm,
    ← sum_sub_distrib]
  refine congrArg (_ + ·) (sum_congr rfl (fun e m => ?_))
  have t := (n.toggle m a b).not.mpr (by simp [w])
  unfold gap
  split_ifs <;> first | solve | ring | tauto

end
end DistanceMoments
