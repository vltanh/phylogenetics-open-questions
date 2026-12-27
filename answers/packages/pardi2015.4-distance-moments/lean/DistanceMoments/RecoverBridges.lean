module

public import DistanceMoments.Near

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

lemma Cactus.valid.additive (n : N.valid) (a : N.near x e) (b : N.far x e z)
    (u : ¬N.far x e y) (L : E → ℝ) :
    N.bridgeLen L y z = N.bridgeLen L x y + N.bridgeLen L x z := by
  rw [bridgeLen,bridgeLen,bridgeLen,← sum_add_distrib]
  refine sum_congr rfl fun f k => ?_
  by_cases p : N.zone f x ↔ N.zone f z
  · rw [gap_zero p,mul_zero,add_zero,← gap_congr (Iff.rfl (a := N.zone f y)) p,gap_symm (N.zone f) y x]
  have i : N.zone f x ↔ N.zone f y :=
    not_not.mp (fun t => u (n.inherit a b (bridge_mem.mp k) p t))
  rw [gap_zero i,mul_zero,zero_add,← gap_congr i (Iff.rfl (a := N.zone f z))]

lemma Cactus.valid.extend_zero (n : N.valid)
    (v : ∀ a b, N.bridgeLen L (N.leaf a) (N.leaf b) = 0) (x : V) (α : X) :
    N.bridgeLen L x (N.leaf α) = 0 := by
  by_cases t : N.tip x
  · obtain ⟨b,rfl⟩ := t
    exact v _ _
  obtain ⟨e,f,s,r,d,ae,af⟩ := n.free t (N.leaf α)
  obtain ⟨β,i⟩ := n.remote s
  obtain ⟨γ,j⟩ := n.remote r
  have q := n.additive s i ae L
  have k := n.additive r j af L
  have l := n.additive r j (n.exclusive s r d i) L
  rw [v] at q k l
  linarith

lemma Cactus.valid.get_bridge (n : N.valid)
    (v : ∀ a b, N.bridgeLen L (N.leaf a) (N.leaf b) = 0) (t : N.treeEdge e) :
    L e = 0 := by
  let x := (N.ends e).1
  let y := (N.ends e).2
  have j : N.joins e x y := Or.inl rfl
  obtain ⟨α,a⟩ := n.remote (show N.near x e from ⟨t,x,j.left,fun _ _ => Iff.rfl⟩)
  have b := (j.through (n.zone t)).mpr rfl
  have c : N.zone e y ↔ N.zone e (N.leaf α) := by unfold far at a;tauto
  have z : N.bridgeLen L x (N.leaf α) - N.bridgeLen L y (N.leaf α) = 0 := by
    rw [n.extend_zero v,n.extend_zero v,sub_zero]
  rw [bridgeLen,bridgeLen,← sum_sub_distrib,sum_eq_single_of_mem e (bridge_mem.mpr t)] at z
  · rw [gap_one (U := N.zone e) (x := x) (y := N.leaf α) a,gap_zero c,
      mul_zero,sub_zero,mul_one] at z
    exact z
  intro f r d
  rw [gap_congr (j.same (n.zone (bridge_mem.mp r)) d.symm) Iff.rfl,sub_self]

end
end DistanceMoments
