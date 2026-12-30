module

public import DistanceMoments.Recover
public import DistanceMoments.Quartet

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

variable {p q : H → ℝ}

omit [Fintype H] [Fintype E] [DecidableEq E] in
lemma Recovered.agree {u v : Metric X} {x y : ℝ} {m : ContrastMoments X}
    (a : Recovered m x u) (b : Recovered m y v) :
    ∃ k : ℝ, ((k = 1 ∧ x = y) ∨ (k = -1 ∧ x = 1 - y)) ∧ ∀ xy, u xy = k * v xy := by
  rcases a with ⟨a,b'⟩|⟨a,b'⟩ <;> rcases b with ⟨c,d⟩|⟨c,d⟩
  · exact ⟨1,Or.inl ⟨rfl,a.symm.trans c⟩,fun xy => by simp [← b',← d]⟩
  · exact ⟨-1,Or.inr ⟨rfl,a.symm.trans c⟩,fun xy => by simp [← b',d]⟩
  · exact ⟨-1,Or.inr ⟨rfl,by linarith⟩,fun xy => by simp [← d,b']⟩
  exact ⟨1,Or.inl ⟨rfl,by linarith⟩,fun xy => by rw [neg_inj.mp (b'.symm.trans d),one_mul]⟩

def Cactus.Signed (N M : Cactus X V E H) (L R : E → ℝ) (p q : H → ℝ) (h : H) :=
  ∃ k : ℝ, ((k = 1 ∧ p h = q h) ∨ (k = -1 ∧ p h = 1 - q h)) ∧
    ∀ x y, N.cycleAt h x → N.cycleAt h y → N.delta L h x y = k * M.delta R h x y

lemma Cactus.SameSkeleton.identify [DecidableEq H] (r : N.SameSkeleton M)
    (n : N.valid) (m : M.valid) (l : ∀ e, 0 < L e)
    (u : N.DisplayPaths F) (v : M.DisplayPaths G) (hp : Interior p) (hq : Interior q)
    (z : ∀ Q, moments p (displayMetric L F) Q = moments q (displayMetric R G) Q)
    (h : H) : N.Signed M L R p q h := by
  obtain ⟨Q,⟨f⟩,i⟩ := n.frame u h l
  obtain ⟨a,b⟩ := (n.affine u L).solution hp i
  rw [z] at a b
  obtain ⟨j,w⟩ := (m.affine v R).isolation hq a
  have e : h = j := by
    by_contra t
    exact w.1 ((f.translate r).other_zero m v t R)
  subst j
  obtain ⟨k,c,d⟩ := b.agree ((m.affine v R).solution hq w).2
  refine ⟨k,c,fun x y sx sy => ?_⟩
  obtain ⟨α,a₁⟩ := n.attachment sx
  obtain ⟨β,b₁⟩ := n.attachment sy
  have t := d (α,β)
  rw [n.response u,m.response v,n.eval_delta a₁ b₁,m.eval_delta (r.attach a₁) (r.attach b₁)] at t
  exact t

omit [Fintype H] [Fintype E] [DecidableEq E] in
lemma Cactus.SameSkeleton.incident (r : N.SameSkeleton M) (v : N.incident e x) : M.incident e x := by
  obtain ⟨y,g⟩ := v.join
  exact ((r.1 _ _ _).mp g).left

omit [Fintype H] in
lemma Cactus.Signed.hub (d : N.Signed M L R p q h)
    (r : N.SameSkeleton M) (n : N.valid) (m : M.valid) (l : ∀ e, 0 < L e) :
    N.hybrid h = M.hybrid h := by
  obtain ⟨k,_,w⟩ := d
  by_contra g
  obtain ⟨x,v,_,b,c⟩ := n.witness_offset h l (M.hybrid h)
  have a := w _ _ (n.hub h) v
  rw [m.delta_zero (r.at_cycle (n.hub h)) (r.at_cycle v) g b,mul_zero] at a
  exact c a

omit [Fintype H] in
lemma Cactus.SameSkeleton.bridge (r : N.SameSkeleton M) (n : N.valid) (m : M.valid)
    (v : N.hybrid h = M.hybrid h) : N.bridge h = M.bridge h := by
  have w := atVertex_mem.mpr (r.incident (n.out h).1)
  rw [v,m.hubSet,mem_insert] at w
  exact w.resolve_right (fun i => (n.out h).2 h (by rw [r.2.2];exact (atCycle_mem.mp i).1))

omit [Fintype H] in
lemma Cactus.SameSkeleton.entries (r : N.SameSkeleton M) (n : N.valid) (m : M.valid)
    (v : N.hybrid h = M.hybrid h) :
    (N.incoming h = M.incoming h) ∨ (∀ b, N.incoming h b = M.incoming h (!b)) := by
  have z (u : Bool) : N.incoming h u = M.incoming h false ∨ N.incoming h u = M.incoming h true :=
    (m.in_at (by rw [← r.2.2];exact (n.entrance h u).1)).mp (v ▸ r.incident (n.entrance h u).2)
  rcases z false with i|i <;> rcases z true with j|j
  · exact False.elim (n.distinct h (i.trans j.symm))
  · exact Or.inl (funext (fun b => by cases b;exact i;exact j))
  · exact Or.inr (fun b => by cases b;exact i;exact j)
  exact False.elim (n.distinct h (i.trans j.symm))

omit [Fintype H] in
lemma Cactus.SameSkeleton.parents (r : N.SameSkeleton M) (n : N.valid) (m : M.valid)
    (z : N.hybrid h = M.hybrid h) (k : N.incoming h u = M.incoming h v) :
    N.parent h u = M.parent h v := by
  have g := (r.1 _ _ _).mp (n.parent_join h u)
  rw [z,k] at g
  exact g.unique (m.parent_join h v)

omit [Fintype H] in
lemma Cactus.Signed.orient (d : N.Signed M L R p q h)
    (r : N.SameSkeleton M) (n : N.valid) (m : M.valid) (l : ∀ e, 0 < L e) (o : ∀ e, 0 < R e) :
    ((N.incoming h = M.incoming h ∧ p h = q h) ∨
      ((∀ b, N.incoming h b = M.incoming h (!b)) ∧ p h = 1 - q h)) ∧
    R (N.incoming h true) - L (N.incoming h true) =
      R (N.incoming h false) - L (N.incoming h false) := by
  have t := d.hub r n m l
  obtain ⟨k,c,w⟩ := d
  have g (u v : Bool) (i : N.incoming h u = M.incoming h v) :
      N.offset L h (N.parent h u) = k * M.offset R h (M.parent h v) := by
    rw [offset,offset,w _ _ (n.hub h) (n.parent_at h u),t,r.parents n m t i]
  have b := n.order h l
  have f := m.order h o
  rcases r.entries n m t with a|a
  · have z := g false false (congrFun a _)
    have y := g true true (congrFun a _)
    rcases c with ⟨rfl,pq⟩|⟨rfl,_⟩
    · refine ⟨Or.inl ⟨a,pq⟩,?_⟩
      rw [n.left_offset,m.left_offset] at z
      rw [n.right_offset,m.right_offset] at y
      unfold shift at z y
      rw [a] at z y ⊢
      linarith
    linarith
  have z := g false true (a false)
  have y := g true false (a true)
  rcases c with ⟨rfl,_⟩|⟨rfl,pq⟩
  · linarith
  refine ⟨Or.inr ⟨a,pq⟩,?_⟩
  rw [n.left_offset,m.right_offset] at z
  rw [n.right_offset,m.left_offset] at y
  unfold shift at z y
  simp only [a,Bool.not_true,Bool.not_false] at z y ⊢
  linarith

omit [Fintype H] in
lemma Cactus.Signed.chain (d : N.Signed M L R p q h)
    (r : N.SameSkeleton M) (n : N.valid) (m : M.valid) (l : ∀ e, 0 < L e) (o : ∀ e, 0 < R e)
    (v : e ∈ N.spine h) : R e = L e := by
  have t := d.hub r n m l
  obtain ⟨k,c,w⟩ := d
  have y : e ∈ M.spine h := by
    have s : e ∈ M.cycle h := by rw [← r.2.2];exact (in_spine.mp v).1
    have a : ¬M.incident e (M.hybrid h) := by
      intro g
      obtain ⟨z,u⟩ := g.join
      have i := ((r.1 _ _ _).mpr u).left
      exact n.spine_ne v i t.symm
    exact in_spine.mpr ⟨s,not_or.mp ((m.in_at s).not.mp a)⟩
  have u (x : V) (b : N.incident e x) : N.offset L h x = k * M.offset R h x := by
    rw [offset,offset,w _ _ (n.hub h) ⟨e,(in_spine.mp v).1,b⟩,t]
  have g : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
  have b := n.step_length v g l
  rw [u _ g.left,u _ g.right,← mul_sub,abs_mul,m.step_length y ((r.1 _ _ _).mp g) o] at b
  rcases c with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at b <;> linarith

end
end DistanceMoments
