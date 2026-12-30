module

public import DistanceMoments.Ports

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}

open scoped Classical

def gap (U : V → Prop) (x y : V) : ℝ := if U x ↔ U y then 0 else 1

lemma gap_zero (m : U x ↔ U y) : gap U x y = 0 := ite_eq_left m
lemma gap_one (m : ¬ (U x ↔ U y)) : gap U x y = 1 := ite_eq_right m

lemma gap_congr (m : U x ↔ U z) (v : U y ↔ U w) : gap U x y = gap U z w :=
  if_congr (iff_congr m v) rfl rfl

lemma gap_symm (U : V → Prop) (x y : V) : gap U x y = gap U y x :=
  if_congr iff_comm rfl rfl

def Cactus.pick (N : Cactus X V E H) (P : E → Prop) :=
  if h : ∃ U, N.cut U P then Classical.choose h else fun _ => False

lemma pick_spec (h : ∃ U, N.cut U P) : N.cut (N.pick P) P := by
  rw [Cactus.pick,dite_eq_left h]
  exact Classical.choose_spec h

def Cactus.zone (N : Cactus X V E H) (e : E) := N.pick (fun f => f = e)

def Cactus.deleted (N : Cactus X V E H) (h : H) (u : Bool) := N.incoming h (!u)

def Cactus.side (N : Cactus X V E H) (h : H) (u : Bool) (e : E) :=
  if e = N.deleted h u then fun _ => False else N.pick (fun f => f = e ∨ f = N.deleted h u)

def Cactus.localLen (N : Cactus X V E H) (L : E → ℝ) (h : H) (u : Bool) (x y : V) :=
  ∑ e ∈ N.cycle h, L e * gap (N.side h u e) x y

def Cactus.delta (N : Cactus X V E H) (L : E → ℝ) (h : H) (x y : V) :=
  N.localLen L h true x y - N.localLen L h false x y

variable [Fintype E] [DecidableEq E] {L : E → ℝ} {F : Switch H → X × X → List E}

def Cactus.bridges (N : Cactus X V E H) : Finset E :=
  univ.filter (fun e => N.treeEdge e)

def Cactus.bridgeLen (N : Cactus X V E H) (L : E → ℝ) (x y : V) :=
  ∑ e ∈ N.bridges, L e * gap (N.zone e) x y

omit [DecidableEq E] in
lemma bridge_mem : e ∈ N.bridges ↔ N.treeEdge e := by simp [Cactus.bridges]

lemma Cactus.valid.zone (n : N.valid) (u : N.treeEdge e) : N.cut (N.zone e) (fun f => f = e) :=
  pick_spec (n.cut_tree u)

lemma Cactus.valid.delete_mem (n : N.valid) (h : H) (u : Bool) : N.deleted h u ∈ N.cycle h :=
  (n.entrance h _).1

lemma Cactus.valid.side (n : N.valid) (m : e ∈ N.cycle h) (v : e ≠ N.deleted h u) :
    N.cut (N.side h u e) (fun f => f = e ∨ f = N.deleted h u) := by
  rw [Cactus.side,ite_eq_right v]
  exact pick_spec (n.cut_pair m (n.delete_mem _ _) v)

lemma Cactus.valid.boundary (n : N.valid) (m : e ∈ N.cycle h)
    (v : N.crosses (N.side h u e) f) : f ∈ N.cycle h := by
  by_cases p : e = N.deleted h u
  · simp [Cactus.crosses,Cactus.side,p] at v
  rcases (n.side m p _).mp v with g|g
  · exact g.symm ▸ m
  exact g.symm ▸ n.delete_mem _ _

lemma Cactus.valid.local_keep (n : N.valid) (m : e ∈ N.cycle h) :
    N.retained s e ↔ e ≠ N.deleted h (s h) := by
  refine ⟨fun v => v h,fun v j z => v ?_⟩
  change e = N.deleted j (s j) at z
  have i := n.one m (z.symm ▸ n.delete_mem j (s j))
  subst j;exact z

lemma Cactus.valid.side_path (n : N.valid) (m : e ∈ N.cycle h)
    (z : N.simplePath x y es) (k : ∀ f ∈ es, N.retained s f) :
    gap (N.side h (s h) e) x y = if e ∈ es then 1 else 0 := by
  by_cases v : e = N.deleted h (s h)
  · have d : e ∉ es := fun l => k _ l h v
    rw [ite_eq_right d]
    simp [gap,Cactus.side,v]
  have j := z.single (e := e) (U := N.side h (s h) e)
    (fun f a => (n.side m v f).trans (or_iff_left (k f a h)))
  split
  next w => exact gap_one (j.mp w)
  next w => exact gap_zero (not_not.mp (fun r => w (j.mpr r)))

lemma Cactus.valid.zone_path (n : N.valid) (m : N.treeEdge e)
    (z : N.simplePath x y es) : gap (N.zone e) x y = if e ∈ es then 1 else 0 := by
  have j := z.single (e := e) (U := N.zone e) (fun f _ => n.zone m f)
  split
  next w => exact gap_one (j.mp w)
  next w => exact gap_zero (not_not.mp (fun r => w (j.mpr r)))

end
end DistanceMoments
