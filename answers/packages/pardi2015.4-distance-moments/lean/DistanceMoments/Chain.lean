module

public import DistanceMoments.Spanning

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

lemma Cactus.valid.on_chain (n : N.valid) (a : N.cycleAt h x) (b : N.cycleAt h y)
    (v : x ≠ N.hybrid h) (w : y ≠ N.hybrid h) :
    N.reach (fun f => f ∈ N.spine h) x y := by
  classical
  let T := N.reach (fun f => f ∈ N.spine h) x
  let U (z : V) := T (if z = N.hybrid h then N.parent h true else z)
  have c : ¬N.crosses U (N.incoming h true) := by
    rw [(n.parent_join h true).cross]
    simp [U,(n.ne (n.parent_join h true)).symm]
  have d (f : E) (i : f ∈ N.cycle h) (k : f ≠ N.incoming h false) : ¬N.crosses U f := by
    by_cases j : f = N.incoming h true
    · exact j.symm ▸ c
    have m := in_spine.mpr ⟨i,k,j⟩
    have z : N.joins f (N.ends f).1 (N.ends f).2 := Or.inl rfl
    intro e
    apply e
    simp only [U,ite_eq_right (n.spine_ne m z.left),ite_eq_right (n.spine_ne m z.right)]
    exact ⟨fun t => t.comp (z.step m),fun t => t.comp (z.rev.step m)⟩
  have g : ¬ N.crosses U (N.incoming h false) := by
    intro l
    obtain ⟨es,t,_,m⟩ := n.circular h
    have k (f : E) : f ∈ es ↔ f ∈ N.cycle h := by rw [← m,List.mem_toFinset]
    refine t.not_single (U := U) ((k _).mpr (n.entrance h false).1) ?_
    exact fun f r => ⟨fun o => by_contra fun j => d f ((k f).mp r) j o,fun e => e.symm ▸ l⟩
  have r := n.uniform a b (U := U) (fun f t o => d f t (fun k => g (k ▸ o)) o)
  simp only [U,ite_eq_right v,ite_eq_right w] at r
  exact r.mp (.refl _ _ _)

lemma Cactus.valid.pick_port (n : N.valid) (h : H) (α : X) :
    ∃ x, N.attached h x α := by
  obtain ⟨es,p⟩ := n.connected (N.leaf α) (N.hybrid h)
  have l := p.reaches (P := fun _ => True) (fun _ _ => trivial)
  by_contra m
  have t : N.reach (fun f => f ∉ N.cycle h) (N.leaf α) (N.hybrid h) := by
    generalize N.hybrid h = z at l ⊢
    induction l with
    | refl => exact .refl _ _ _
    | tail _ q ih =>
      obtain ⟨f,_,g⟩ := q
      exact ih.comp (g.step (fun k => m ⟨_,⟨f,k,g.left⟩,ih.rev⟩))
  exact m ⟨_,n.hub h,t.rev⟩

lemma Cactus.valid.port_unique (n : N.valid) (a : N.attached h x α)
    (b : N.attached h y α) : x = y := n.separate a.1 b.1 (a.2.comp b.2.rev)

omit [Fintype E] [DecidableEq E] in
lemma Cactus.delta_swap (N : Cactus X V E H) (L : E → ℝ) (h : H) (x y : V) :
    N.delta L h x y = N.delta L h y x := by
  have t (u) : N.localLen L h u x y = N.localLen L h u y x :=
    sum_congr rfl (fun _ _ => congrArg (_ * ·) (gap_symm _ _ _))
  rw [delta,delta,t true,t false]

omit [Fintype E] [DecidableEq E] in
lemma Cactus.delta_refl (N : Cactus X V E H) (L : E → ℝ) (h : H) (x : V) :
    N.delta L h x x = 0 := by simp [delta,localLen,gap]

omit [Fintype E] [DecidableEq E] in
lemma Cactus.simplePath.monochrome (p : N.simplePath x y es)
    (k : ∀ f ∈ es, N.crosses U f ↔ f = e) (z : U x ↔ U y)
    (i : f ∈ es) (q : N.incident f a) : U x ↔ U a := by
  have t := (p.single k).not.mpr (not_not.mpr z)
  obtain ⟨vs,_,_,b⟩ := p.unpack
  have u := b.visit (P := fun g => g ∈ es) (fun _ c => c) (b.visited i q)
  exact u.iff_of fun g x y m j => not_not.mp fun l => t ((k g m).mp (j.cross.mpr l) ▸ m)

lemma Cactus.valid.compatible (n : N.valid) (u : ∀ g, N.retained s g → (N.crosses U g ↔ g = e))
    (w : ∀ g, N.retained s g → (N.crosses W g ↔ g = f))
    (i : U a ↔ U b) (j : U c ↔ U d) (l : ¬(W a ↔ W b)) (m : ¬(W c ↔ W d)) :
    U a ↔ U c := by
  have t (x y : V) (u₁ : U x ↔ U y) (w₁ : ¬(W x ↔ W y)) : U x ↔ U (N.ends f).1 := by
    obtain ⟨es,p,q⟩ := (n.connected_choice s x y).simple
    have k := (p.single (e := f) (U := W) (fun g v => w g (q _ v))).mpr w₁
    exact p.monochrome (fun g v => u g (q _ v)) u₁ k (Or.inl rfl)
  exact (t _ _ i l).trans (t _ _ j m).symm

lemma Cactus.valid.kept_side (n : N.valid) (k : e ∈ N.spine h) :
    ∀ f, N.retained (fun _ => true) f → (N.crosses (N.side h true e) f ↔ f = e) :=
  fun f v => (n.side (in_spine.mp k).1 (spine_keep k true) f).trans (or_iff_left (v h))

lemma Cactus.valid.cut_order (n : N.valid) (k : e ∈ N.spine h)
    (b : ¬(N.side h true e (N.hybrid h) ↔ N.side h true e x))
    (c : N.side h true e (N.hybrid h) ↔ N.side h true e y)
    (m : f ∈ N.spine h) :
    gap (N.side h true f) (N.hybrid h) x - gap (N.side h true f) (N.hybrid h) y =
      gap (N.side h true f) x y := by
  let S := N.side h true f
  let T := N.side h true e
  have a (g : E) (l : g ∈ N.spine h) :
      ¬(N.side h true g (N.hybrid h) ↔ N.side h true g (N.parent h false)) :=
    ((n.parent_join h false).through (n.side (in_spine.mp l).1 (spine_keep l true))).mpr (Or.inr rfl)
  have t : T (N.parent h false) ↔ T x := by
    have z := a _ k
    unfold T
    tauto
  have p : (S (N.hybrid h) ↔ S x) → (S (N.hybrid h) ↔ S y) := by
    intro i
    by_contra j
    have r : ¬(S (N.parent h false) ↔ S x) := fun q => a _ m (i.trans q.symm)
    exact a _ k (n.compatible (n.kept_side k) (n.kept_side m) c t j r)
  change gap S (N.hybrid h) x - gap S (N.hybrid h) y = gap S x y
  by_cases v : S (N.hybrid h) ↔ S x
  · rw [gap_zero v,gap_zero (p v),gap_zero (v.symm.trans (p v)),sub_zero]
  by_cases w : S (N.hybrid h) ↔ S y
  · rw [gap_one v,gap_zero w,gap_one (U := S) (x := x) (y := y) (fun t => v (w.trans t.symm)),sub_zero]
  have z : S x ↔ S y := by clear p;tauto
  rw [gap_one v,gap_one w,gap_zero z,sub_self]

end
end DistanceMoments
