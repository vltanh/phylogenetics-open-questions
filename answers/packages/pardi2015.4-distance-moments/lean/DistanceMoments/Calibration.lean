module

public import DistanceMoments.Wiring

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
variable [Fintype H]

variable {p : H → ℝ}

def Cactus.half (N : Cactus X V E H) (L : E → ℝ) (h : H) :=
  (∑ e ∈ N.cycle h, L e) / 2

def Cactus.adjusted (N : Cactus X V E H) (L : E → ℝ) (e : E) :=
  L e + ∑ h, if e = N.bridge h then N.half L h else 0

def Cactus.reduced (N : Cactus X V E H) (L : E → ℝ) (p : H → ℝ) (h : H) (x y : V) :=
  N.localLen L h false x y + p h * N.delta L h x y -
    N.half L h * gap (· = N.hybrid h) x y

def Cactus.dist (N : Cactus X V E H) (L : E → ℝ) (x y : V) :=
  N.bridgeLen (N.adjusted L) x y

omit [Fintype E] in
lemma Cactus.adjusted_pos (N : Cactus X V E H) (l : ∀ e, 0 < L e) (e : E) :
    0 < N.adjusted L e := by
  refine add_pos_of_pos_of_nonneg (l e) (sum_nonneg (fun h _ => ?_))
  split
  · exact div_nonneg (sum_nonneg fun _ _ => (l _).le) (by norm_num)
  exact le_rfl

omit [Fintype H] [Fintype E] [DecidableEq E] in
lemma Cactus.reduced_swap (N : Cactus X V E H) (L : E → ℝ) (p : H → ℝ) (h : H) (x y : V) :
    N.reduced L p h x y = N.reduced L p h y x := by
  have b : N.localLen L h false x y = N.localLen L h false y x :=
    sum_congr rfl fun _ _ => congrArg (_ * ·) (gap_symm _ _ _)
  rw [reduced,reduced,N.delta_swap,b,gap_symm]

omit [Fintype H] [Fintype E] [DecidableEq E] in
lemma Cactus.reduced_self (N : Cactus X V E H) (L : E → ℝ) (p : H → ℝ) (h : H) (x : V) :
    N.reduced L p h x x = 0 := by simp [reduced,N.delta_refl,localLen,gap]

omit [Fintype H] in
lemma Cactus.valid.reduced_ord (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (l : ∀ e, 0 < L e) (p : H → ℝ) :
    N.reduced L p h x y = |N.offset L h x - N.offset L h y| / 2 := by
  have z := n.delta_zero a.1 b.1 a.2 b.2 L
  rw [reduced,n.chain_distance a b l,z,gap_zero (U := (· = N.hybrid h))
    (x := x) (y := y) (by simp [a.2,b.2])]
  unfold delta at z
  linarith

omit [Fintype H] in
lemma Cactus.valid.reduced_hub (n : N.valid) (a : N.ordinary h x) (L : E → ℝ) (p : H → ℝ) :
    N.reduced L p h (N.hybrid h) x = (p h - 1/2) * N.offset L h x := by
  rw [reduced,offset,delta,half,gap_one (U := (· = N.hybrid h)) (x := N.hybrid h)
    (y := x) (by simp [a.2])]
  linarith [n.balanced a L]

omit [Fintype H] in
lemma Cactus.valid.exit_gap (n : N.valid) (u : N.DisplayPaths F)
    (a : N.attached h x α) (b : N.attached h y β) :
    gap (N.zone (N.bridge h)) (N.leaf α) (N.leaf β) = gap (· = N.hybrid h) x y := by
  let s : Switch H := fun _ => true
  let e := N.incoming h true
  have t := (n.entrance h true).1
  have z := n.side_path t (u s (α,β)).1 (u s (α,β)).2
  have k : ∀ g, N.crosses (N.side h true e) g → g ∈ N.cycle h := fun _ m => n.boundary t m
  have r := gap_congr (U := N.side h true e)
    (a.2.rev.iff_of (fun _ _ _ i j => not_not.mp (fun d => i (k _ (j.cross.mpr d)))))
    (b.2.rev.iff_of (fun _ _ _ i j => not_not.mp (fun d => i (k _ (j.cross.mpr d)))))
  have i := n.zone_path (n.out h).2 (u s (α,β)).1
  simp only [n.bridge_entry u] at i
  exact i.trans (z.symm.trans (r.trans (n.enter_gap a.1 b.1 true)))

lemma Cactus.valid.adjust (n : N.valid) (L : E → ℝ) (x y : V) :
    N.dist L x y = N.bridgeLen L x y +
      ∑ h, N.half L h * gap (N.zone (N.bridge h)) x y := by
  simp only [dist,bridgeLen,adjusted,add_mul,sum_add_distrib,sum_mul]
  refine congrArg (_ + ·) ?_
  rw [sum_comm]
  refine sum_congr rfl (fun h _ => ?_)
  rw [sum_eq_single_of_mem (N.bridge h) (bridge_mem.mpr (n.out h).2),ite_eq_left rfl]
  exact fun e _ d => by rw [ite_eq_right d,zero_mul]

lemma Cactus.valid.expected (n : N.valid) (u : N.DisplayPaths F) (L : E → ℝ) (p : H → ℝ)
    (α β : X) :
    mean p (displayMetric L F) (α,β) = N.bridgeLen L (N.leaf α) (N.leaf β) +
      ∑ h, (N.localLen L h false (N.leaf α) (N.leaf β) +
        p h * N.delta L h (N.leaf α) (N.leaf β)) := by
  classical
  have z := (n.affine u L).centered p (fun _ => false) (α,β)
  rw [n.display u] at z
  simp only [n.response u,noise,bit,Bool.false_eq_true,↓reduceIte,zero_sub,neg_mul,
    sum_neg_distrib] at z
  rw [sum_add_distrib]
  linarith

end
end DistanceMoments
