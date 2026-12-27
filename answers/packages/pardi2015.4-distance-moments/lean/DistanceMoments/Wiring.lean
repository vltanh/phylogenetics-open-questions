module

public import DistanceMoments.Rows

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H V' E' J : Type} {N : Cactus X V E H} {M : Cactus X V' E' J}
    {L : E → ℝ} {R : E' → ℝ} {p : H → ℝ} {q : J → ℝ}
    {x y z : V} {x' y' z' : V'} {h : H} {α β γ : X}
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']


structure Wiring (N : Cactus X V E H) (M : Cactus X V' E' J)
    (L : E → ℝ) (R : E' → ℝ) (p : H → ℝ) (q : J → ℝ) where
  n : N.valid
  m : M.valid
  l : ∀ e, 0 < L e
  r : ∀ e, 0 < R e
  idx : H ≃ J
  k : H → ℝ
  sign : ∀ h, (k h = 1 ∧ p h = q (idx h)) ∨ (k h = -1 ∧ p h = 1 - q (idx h))
  row : ∀ h α β, N.row L h α β = k h * M.row R (idx h) α β

lemma wire [Fintype H] [Fintype J] (n : N.valid) (m : M.valid)
    (l : ∀ e, 0 < L e) (r : ∀ e, 0 < R e) (hp : Interior p) (hq : Interior q)
    {F : Switch H → X × X → List E} {G : Switch J → X × X → List E'}
    (u : N.DisplayPaths F) (v : M.DisplayPaths G)
    (z : ∀ Q, moments p (displayMetric L F) Q = moments q (displayMetric R G) Q) :
    Nonempty (Wiring N M L R p q) := by
  classical
  obtain ⟨a,b⟩ := Proof.cactus_responses N n L l F u
  obtain ⟨c,d⟩ := Proof.cactus_responses M m R r G v
  obtain ⟨e,t⟩ := reindex_match b d (a.matching c hp hq b d z)
    (c.matching a hq hp d b (fun Q => (z Q).symm))
  have g (h : H) : ∃ k : ℝ, ((k = 1 ∧ p h = q (e h)) ∨ (k = -1 ∧ p h = 1 - q (e h))) ∧
      ∀ α β, N.row L h α β = k * M.row R (e h) α β := by
    rcases t h with ⟨w,s⟩|⟨w,s⟩
    · refine ⟨1,Or.inl ⟨rfl,w⟩,fun α β => ?_⟩
      simpa only [Cactus.row,n.response u,m.response v,one_mul] using (congrFun s (α,β))
    refine ⟨-1,Or.inr ⟨rfl,w⟩,fun α β => ?_⟩
    simpa only [Cactus.row,n.response u,m.response v,Pi.neg_apply,neg_one_mul] using (congrFun s (α,β))
  choose k i j using g
  exact ⟨⟨n,m,l,r,e,k,i,j⟩⟩

namespace Wiring
variable (w : Wiring N M L R p q)

def rev : Wiring M N R L q p := by
  refine ⟨w.m,w.n,w.r,w.l,w.idx.symm,fun j => w.k (w.idx.symm j),?_,?_⟩
  · intro j
    have t := w.sign (w.idx.symm j)
    rw [Equiv.apply_symm_apply] at t
    exact t.imp (fun ⟨a,b⟩ => ⟨a,b.symm⟩) (fun ⟨a,b⟩ => ⟨a,by linarith⟩)
  intro j α β
  have t := w.row (w.idx.symm j) α β
  rw [Equiv.apply_symm_apply] at t
  rw [t]
  rcases w.sign (w.idx.symm j) with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] <;> ring

lemma nonzero (h : H) : w.k h ≠ 0 := by
  rcases w.sign h with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] <;> norm_num

def port (h : H) (x : V) (y : V') : Prop :=
  ∃ α, N.attached h x α ∧ M.attached (w.idx h) y α

lemma port_rev (a : w.port h x x') : w.rev.port (w.idx h) x' x := by
  obtain ⟨α,u,v⟩ := a
  exact ⟨α,v,by change N.attached (w.idx.symm (w.idx h)) x α;simpa⟩

lemma port_left (a : w.port h x x') : N.cycleAt h x := a.choose_spec.1.1

lemma port_right (a : w.port h x x') : M.cycleAt (w.idx h) x' := a.choose_spec.2.1

lemma cover (v : N.cycleAt h x) : ∃ x', w.port h x x' := by
  obtain ⟨α,u⟩ := w.n.attachment v
  obtain ⟨y,v⟩ := w.m.pick_port (w.idx h) α
  exact ⟨y,α,u,v⟩

lemma port_eq (a : w.port h x x') (b : w.port h y y') : x = y ↔ x' = y' := by
  obtain ⟨α,u,v⟩ := a
  obtain ⟨β,i,j⟩ := b
  rw [← w.n.rows u i w.l,← w.m.rows v j w.r]
  rw [funext_iff,funext_iff]
  exact forall_congr' fun t => by rw [w.row,w.row,mul_right_inj' (w.nonzero h)]

lemma attach (a : w.port h x x') (v : N.attached h x α) : M.attached (w.idx h) x' α := by
  obtain ⟨z,t⟩ := w.m.pick_port (w.idx h) α
  exact ((w.port_eq a ⟨α,v,t⟩).mp rfl).symm ▸ t

lemma hub (a : w.port h x x') : x = N.hybrid h ↔ x' = M.hybrid (w.idx h) := by
  obtain ⟨α,u,v⟩ := a
  rw [w.n.hub_row u w.l,w.m.hub_row v w.r]
  simp only [w.row,mul_ne_zero_iff,w.nonzero,ne_eq,mul_right_inj' (w.nonzero h),
    not_false_eq_true,true_and]

lemma port_hub (h : H) : w.port h (N.hybrid h) (M.hybrid (w.idx h)) := by
  obtain ⟨z,t⟩ := w.cover (w.n.hub h)
  exact (w.hub t).mp rfl ▸ t

lemma ord (a : w.port h x x') (u : N.ordinary h x) : M.ordinary (w.idx h) x' :=
  ⟨w.port_right a,(w.hub a).not.mp u.2⟩

lemma delta (a : w.port h x x') (b : w.port h y y') :
    N.delta L h x y = w.k h * M.delta R (w.idx h) x' y' := by
  obtain ⟨α,u,v⟩ := a
  obtain ⟨β,i,j⟩ := b
  rw [← w.n.eval_delta u i,← w.m.eval_delta v j]
  exact w.row _ _ _

lemma offset (a : w.port h x x') : N.offset L h x = w.k h * M.offset R (w.idx h) x' :=
  w.delta (w.port_hub _) a

lemma span (a : w.port h x x') (b : w.port h y y') :
    |N.offset L h x - N.offset L h y| =
      |M.offset R (w.idx h) x' - M.offset R (w.idx h) y'| := by
  rw [w.offset a,w.offset b,← mul_sub,abs_mul]
  rcases w.sign h with ⟨t,_⟩|⟨t,_⟩ <;> simp [t]

end Wiring

end
end DistanceMoments
