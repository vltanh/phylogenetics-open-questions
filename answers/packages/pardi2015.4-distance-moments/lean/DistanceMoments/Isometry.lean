module

public import DistanceMoments.Reindex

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

omit [Fintype H] in
lemma Cactus.valid.credit (n : N.valid) (L : E → ℝ) (h : H) (u : Bool) :
    N.half L h - L (N.incoming h u) =
      (if u then -1 else 1) * N.offset L h (N.parent h u) / 2 := by
  have v : N.incoming h false ∉ insert (N.incoming h true) (N.spine h) := by
    simp [in_spine,n.distinct]
  have w : N.incoming h true ∉ N.spine h := by simp [in_spine]
  rw [half,n.decompose,sum_insert v,sum_insert w]
  cases u <;> simp [n.left_offset,n.right_offset,shift] <;> ring

lemma Cactus.valid.bridge_length (n : N.valid) (t : N.treeEdge e) (g : N.joins e x y)
    (L : E → ℝ) : N.dist L x y = N.adjusted L e := by
  rw [dist,bridgeLen,sum_eq_single_of_mem e (bridge_mem.mpr t)]
  · rw [gap_one ((g.through (n.zone t)).mpr rfl),mul_one]
  intro f m q
  rw [gap_zero (g.same (n.zone (bridge_mem.mp m)) q.symm),mul_zero]

section Different
variable {V' E' J : Type} {M₁ : Cactus X V' E' J}
    {R₁ : E' → ℝ} {p : H → ℝ} {q : J → ℝ}
variable [Fintype E'] [DecidableEq E']

variable [Fintype J]


namespace MapFit
variable (w : MapFit N M₁ L R₁ p q)

def move (h : H) := N.half L h - M₁.half R₁ (w.idx h)

lemma incoming (h : H) (u : Bool) :
    R₁ (w.ρ (N.incoming h u)) = L (N.incoming h u) - w.move h := by
  have i := w.n.credit L h u
  unfold move
  rcases w.sign h with ⟨a,_⟩|⟨a,_⟩
  · have t : (w.k h = 1 ∧ u = u) ∨ (w.k h = -1 ∧ u = !u) := Or.inl ⟨a,rfl⟩
    rw [w.toWiring.offset (w.toWiring.lift_parent h u u t),a] at i
    rw [w.entry h u u t]
    linarith [w.m.credit R₁ (w.idx h) u]
  have t : (w.k h = 1 ∧ u = !u) ∨ (w.k h = -1 ∧ u = !(!u)) := Or.inr ⟨a,by simp⟩
  rw [w.toWiring.offset (w.toWiring.lift_parent h u (!u) t),a] at i
  rw [w.entry h u (!u) t]
  have j := w.m.credit R₁ (w.idx h) (!u)
  cases u <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at i j ⊢ <;>
    linarith

lemma along (t : e ∈ N.spine h) : R₁ (w.ρ e) = L e := by
  have g : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
  have i : N.ordinary h (N.ends e).1 := ⟨⟨e,(in_spine.mp t).1,g.left⟩,w.n.spine_ne t g.left⟩
  have j : N.ordinary h (N.ends e).2 := ⟨⟨e,(in_spine.mp t).1,g.right⟩,w.n.spine_ne t g.right⟩
  have v := (w.point _).2 h i.1
  have b := (w.point _).2 h j.1
  obtain ⟨f,m,z⟩ := w.toWiring.chain_step v b i j (w.n.ne g) ⟨e,t,g⟩
  have a := w.toWiring.span v b
  rw [w.n.step_length t g w.l,w.m.step_length m z w.r] at a
  rw [w.m.same ((w.ends _ _ _).mp g) z]
  linarith

lemma on_loop (t : e ∈ N.cycle h) : R₁ (w.ρ e) = L e + N.Transfer w.move e := by
  have d (i : H) : N.bridge i ≠ e := fun v => (w.n.out i).2 h (v.symm ▸ t)
  rw [Cactus.Transfer,sum_eq_single_of_mem h (mem_univ _),ite_eq_right (d h)]
  · split
    next v =>
      rcases v with a|a <;> rw [← a,w.incoming] <;> ring
    next v =>
      rw [w.along (in_spine.mpr ⟨t,Ne.symm (not_or.mp v).1,Ne.symm (not_or.mp v).2⟩)]
      ring
  intro j _ b
  have z (u : Bool) : N.incoming j u ≠ e := fun g =>
    b (w.n.one (w.n.entrance j u).1 (g.symm ▸ t))
  simp [d,z]

lemma off_loop (t : N.treeEdge e) : R₁ (w.ρ e) = L e + N.Transfer w.move e := by
  have g : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
  have k := w.toTreeFit.dist (w.point _).1 (w.point _).1 (x := (N.ends e).1) (y := (N.ends e).2)
  rw [w.n.bridge_length t g,w.m.bridge_length (w.tree t) ((w.ends _ _ _).mp g),
    Cactus.adjusted,Cactus.adjusted] at k
  have a : N.Transfer w.move e =
      (∑ h, if e = N.bridge h then N.half L h else 0) -
      ∑ j, if w.ρ e = M₁.bridge j then M₁.half R₁ j else 0 := by
    rw [← Equiv.sum_comp w.idx (fun j => if w.ρ e = M₁.bridge j then M₁.half R₁ j else 0),
      ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    have z (u : Bool) : N.incoming h u ≠ e := fun v => t h (v ▸ (w.n.entrance h u).1)
    rw [← w.exit]
    simp [z,eq_comm (a := N.bridge h),move]
    split <;> simp
  rw [a]
  linarith

lemma length (e : E) : R₁ (w.ρ e) = L e + N.Transfer w.move e := by
  by_cases g : N.treeEdge e
  · exact w.off_loop g
  unfold Cactus.treeEdge at g
  push Not at g
  obtain ⟨h,r⟩ := g
  exact w.on_loop r

end MapFit
end Different

end
end DistanceMoments
