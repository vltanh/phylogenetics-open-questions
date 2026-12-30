module

public import DistanceMoments.Degree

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

lemma Cactus.valid.on_cycle (n : N.valid) (m : N.cycleAt h x) (k : N.cycleAt h y) :
    N.reach (fun f => f ∈ N.cycle h) x y := by
  obtain ⟨es,⟨_,_,a,vs,_,u⟩,_,v⟩ := n.circular h
  have z (w : V) (c : N.cycleAt h w) : N.reach (fun f => f ∈ N.cycle h) a w := by
    obtain ⟨f,s,t⟩ := c
    exact u.visit (fun g l => by simp [← v,l]) (u.visited (e := f) (List.mem_toFinset.mp (v.symm ▸ s)) t)
  exact (z _ m).rev.comp (z _ k)

lemma Cactus.valid.large (n : N.valid) (h : H) : 4 ≤ (N.cycle h).card := by
  obtain ⟨es,⟨_,d,_⟩,l,b⟩ := n.circular h
  rw [← b,List.toFinset_card_of_nodup d]
  exact l

lemma Cactus.valid.no_triangle (n : N.valid) (i : N.joins e x y)
    (j : N.joins f y z) (km : N.joins k z x) : False := by
  have a := n.ne i
  have b := n.ne j
  have c := n.ne km
  have d : e ≠ f := fun l => c (j.unique (l ▸ i.rev))
  have g : f ≠ k := fun l => a (km.unique (l ▸ j.rev))
  have u : e ≠ k := fun l => b ((l ▸ i : N.joins k x y).unique km.rev)
  have t : N.simpleCycle [e,f,k] :=
    ⟨by simp,by simp [d,g,u],x,[y,z],by simp [a,b,c.symm],i,j,km,trivial⟩
  obtain ⟨h,m⟩ := n.full t
  have w := n.large h
  rw [← m,List.toFinset_card_of_nodup t.2.1] at w
  simp at w

def Cactus.spine (N : Cactus X V E H) (h : H) :=
  (N.cycle h).filter (fun e => e ≠ N.incoming h false ∧ e ≠ N.incoming h true)

omit [Fintype E] in
lemma in_spine : e ∈ N.spine h ↔
    e ∈ N.cycle h ∧ e ≠ N.incoming h false ∧ e ≠ N.incoming h true := mem_filter

lemma Cactus.valid.spine_ne (n : N.valid) (r : e ∈ N.spine h) (g : N.incident e x) :
    x ≠ N.hybrid h := by
  rintro rfl
  have v := in_spine.mp r
  have y := atCycle_mem.mpr ⟨v.1,g⟩
  rw [n.entrySet,mem_insert,mem_singleton] at y
  exact y.elim v.2.1 v.2.2

lemma Cactus.valid.decompose (n : N.valid) (h : H) :
    N.cycle h = insert (N.incoming h false) (insert (N.incoming h true) (N.spine h)) := by
  ext e
  rw [mem_insert,mem_insert,in_spine]
  have f := (n.entrance h false).1
  have g := (n.entrance h true).1
  grind

lemma Cactus.valid.spine_pos (n : N.valid) (h : H) : (N.spine h).Nonempty := by
  by_contra! q
  have v := n.large h
  rw [n.decompose,q,insert_empty_eq,card_pair (n.distinct h)] at v
  omega

def Cactus.parent (N : Cactus X V E H) (h : H) (u : Bool) : V := by
  classical
  exact if (N.ends (N.incoming h u)).1 = N.hybrid h then
    (N.ends (N.incoming h u)).2 else (N.ends (N.incoming h u)).1

lemma Cactus.valid.parent_join (n : N.valid) (h : H) (u : Bool) :
    N.joins (N.incoming h u) (N.hybrid h) (N.parent h u) := by
  have y := (n.entrance h u).2
  unfold incident at y
  unfold parent
  split
  next m => exact Or.inl (by rw [← m])
  next m =>
    have k := y.resolve_left (Ne.symm m)
    exact Or.inr (by rw [k])

lemma Cactus.valid.parent_at (n : N.valid) (h : H) (u : Bool) : N.cycleAt h (N.parent h u) :=
  ⟨N.incoming h u,(n.entrance h u).1,(n.parent_join h u).right⟩

lemma Cactus.valid.diff_parents (n : N.valid) (h : H) :
    N.parent h false ≠ N.parent h true := by
  intro l
  have a := n.parent_join h false
  rw [l] at a
  exact n.distinct h (n.same a (n.parent_join h true))

lemma Cactus.valid.spare (n : N.valid) (h : H) (u : Bool) :
    ∃ e ∈ N.spine h, ∃ x, N.joins e (N.parent h u) x ∧ x ≠ N.parent h (!u) := by
  obtain ⟨e,r,z⟩ := exists_mem_ne (show 1 < (N.atCycle h (N.parent h u)).card by
    rw [n.card_cycle (n.parent_at h u)];omega) (N.incoming h u)
  have ⟨m,k⟩ := atCycle_mem.mp r
  obtain ⟨x,g⟩ := k.join
  have b : e ≠ N.incoming h (!u) := by
    intro q
    have v := (n.parent_join h (!u)).cases (q ▸ k)
    cases u
    · exact v.elim (n.ne (n.parent_join h false)).symm (n.diff_parents h)
    exact v.elim (n.ne (n.parent_join h true)).symm (n.diff_parents h).symm
  refine ⟨e,in_spine.mpr ⟨m,?_⟩,x,g,fun f => n.no_triangle (k := N.incoming h (!u)) (n.parent_join h u) g ?_⟩
  · cases u
    · exact ⟨z,b⟩
    exact ⟨b,z⟩
  rw [f]
  exact (n.parent_join h (!u)).rev

end
end DistanceMoments
