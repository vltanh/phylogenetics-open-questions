module

public import DistanceMoments.Branch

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

omit [Fintype E] [DecidableEq E] in
lemma Cactus.reach.stay (m : N.reach P x y) (v : ∀ e a b, P e → N.joins e a b → (U a ↔ U b))
    (p : U x) (i : ∀ e a, P e → N.incident e a → U a → T e) : N.reach T x y := by
  induction m with
  | refl => exact .refl _ _ _
  | tail m z ih =>
    obtain ⟨e,t,k⟩ := z
    exact ih.comp (k.step (i _ _ t k.left ((Cactus.reach.iff_of m v).mp p)))

lemma Cactus.valid.inside (n : N.valid) (u : N.cut U (fun f => f = e))
    (v : U x ↔ U y) : N.reach (fun f => f ≠ e) x y := by
  obtain ⟨es,a⟩ := n.connected x y
  have b := a.single (e := e) (U := U) (fun f _ => u f)
  exact a.reaches fun f m h => b.mp (h ▸ m) v

lemma Cactus.valid.cycle_exterior (n : N.valid) (v : N.cycleAt h x)
    (u : N.incident e x) (m : e ∉ N.cycle h) : N.treeEdge e :=
  fun j a => m (n.only (h := j) ⟨e,a,u⟩ v ▸ a)

lemma Cactus.valid.uniform (n : N.valid) (v : N.cycleAt h x) (w : N.cycleAt h y)
    (z : ∀ f ∈ N.cycle h, ¬N.crosses U f) : U x ↔ U y :=
  (n.on_cycle v w).iff_of (fun _ _ _ m i => not_not.mp fun a => z _ m (i.cross.mpr a))

lemma Cactus.valid.same_region (n : N.valid) (v : N.cycleAt h x) (w : N.cycleAt h y)
    (m : N.treeEdge e) (u : N.cut U (fun f => f = e)) : U x ↔ U y :=
  n.uniform v w (fun _ r k => m h ((u _).mp k ▸ r))

lemma Cactus.valid.separate (n : N.valid) (v : N.cycleAt h x) (w : N.cycleAt h y)
    (m : N.reach (fun f => f ∉ N.cycle h) x y) : x = y := by
  obtain ⟨es,r,p⟩ := m.simple
  cases es with
  | nil => exact r.nil
  | cons e es =>
    obtain ⟨z,k,_⟩ := r.uncons
    have a := n.cycle_exterior v k.left (p e (by simp))
    obtain ⟨U,u⟩ := n.cut_tree a
    exact False.elim (((r.single (e := e) (U := U) (fun f _ => u f)).mp (by simp))
      (n.same_region v w a u))

def Cactus.attached (N : Cactus X V E H) (h : H) (x : V) (α : X) :=
  N.cycleAt h x ∧ N.reach (fun e => e ∉ N.cycle h) x (N.leaf α)

lemma Cactus.valid.attachment (n : N.valid) (v : N.cycleAt h x) :
    ∃ α, N.attached h x α := by
  obtain ⟨e,m,k⟩ := n.exterior v
  obtain ⟨y,i⟩ := k.join
  obtain ⟨α,es,l,d⟩ := n.outside_leaf k m
  obtain ⟨U,u⟩ := n.cut_tree m
  have a := (l.single (e := e) (U := U) (fun f _ => u f)).mp d
  have b := (i.through u).mpr rfl
  have r := n.inside u (show U y ↔ U (N.leaf α) by tauto)
  refine ⟨α,v,(i.step (P := fun f => f ∉ N.cycle h) (m h)).comp ?_⟩
  refine r.stay (U := fun z => ¬(U x ↔ U z)) ?_ b ?_
  · intro f x y q z
    exact iff_congr Iff.rfl (z.same u q) |>.not
  exact fun f z _ c t g => t (n.same_region v ⟨f,g,c⟩ m u)

lemma Cactus.valid.different (n : N.valid) (v : N.attached h x α) (w : N.attached h y β)
    (m : x ≠ y) : α ≠ β := by
  rintro rfl
  exact m (n.separate v.1 w.1 (v.2.comp w.2.rev))

omit [Fintype E] [DecidableEq E] in
lemma Cactus.SameSkeleton.reach (r : N.SameSkeleton M) (v : N.reach P x y) : M.reach P x y := by
  induction v with
  | refl => exact .refl _ _ _
  | tail _ m ih =>
    obtain ⟨e,l,k⟩ := m
    exact ih.comp (((r.1 _ _ _).mp k).step l)

omit [Fintype E] [DecidableEq E] in
lemma Cactus.SameSkeleton.at_cycle (r : N.SameSkeleton M) (v : N.cycleAt h x) :
    M.cycleAt h x := by
  obtain ⟨e,m,u⟩ := v
  obtain ⟨y,k⟩ := u.join
  exact ⟨e,by rw [← r.2.2];exact m,((r.1 _ _ _).mp k).left⟩

omit [Fintype E] [DecidableEq E] in
lemma Cactus.SameSkeleton.attach (r : N.SameSkeleton M) (v : N.attached h x α) :
    M.attached h x α := by
  refine ⟨r.at_cycle v.1,?_⟩
  rw [← r.2.2,← r.2.1]
  exact r.reach v.2

lemma Cactus.valid.port_agree (n : N.valid) (i : h ≠ j)
    (a : N.attached h x α) (b : N.attached h y β) (w : x ≠ y)
    (v : ∀ f, N.crosses U f → f ∈ N.cycle j) :
    (U x ↔ U (N.leaf α)) ∨ (U y ↔ U (N.leaf β)) := by
  by_contra d
  have t := not_or.mp d
  obtain ⟨e,c,d,u,_,k,g⟩ := a.2.witness t.1
  obtain ⟨f,p,q,z,_,l,m⟩ := b.2.witness t.2
  have c₁ : N.cycleAt j c := ⟨e,v _ (k.cross.mpr g),k.left⟩
  have c₂ : N.cycleAt j p := ⟨f,v _ (l.cross.mpr m),l.left⟩
  have r := (n.on_cycle c₁ c₂).mono (T := fun g => g ∉ N.cycle h)
    (fun _ d y => i (n.one y d))
  exact w (n.separate a.1 b.1 ((u.comp r).comp z.rev))

end
end DistanceMoments
