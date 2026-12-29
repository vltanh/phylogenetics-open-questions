module

public import DistanceMoments.Neighbors

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H V' E' J : Type} {N : Cactus X V E H} {M : Cactus X V' E' J}
    {L : E → ℝ} {R : E' → ℝ} {p : H → ℝ} {q : J → ℝ}
    {x y z : V} {x' y' z' : V'} {h : H} {α β γ : X}
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

variable [Fintype H] [Fintype J]

namespace TreeFit
variable (w : TreeFit N M L R p q)

lemma permute {φ : V ≃ V'} (a : ∀ x, w.corr x (φ x)) :
    ∃ ρ : E ≃ E', ∀ e x y, N.joins e x y ↔ M.joins (ρ e) (φ x) (φ y) := by
  have b (e) : ∃ f, M.joins f (φ (N.ends e).1) (φ (N.ends e).2) :=
    w.edge (e := e) (Or.inl rfl) (a _) (a _)
  choose g t using b
  have i (e x y) : N.joins e x y → M.joins (g e) (φ x) (φ y) := by
    intro r
    have v := t e
    rcases r with r|r
    · rw [r] at v;exact v
    rw [r] at v;exact v.rev
  have l (e x y) (r : M.joins (g e) (φ x) (φ y)) : N.joins e x y := by
    rcases t e with h|h <;> rcases r with v|v <;>
      have z := Prod.mk.inj (h.symm.trans v) <;>
      simp only [EmbeddingLike.apply_eq_iff_eq] at z <;> simp [Cactus.joins,← z.1,← z.2]
  have u : Function.Injective g := by
    intro e k s
    have v := t e
    rw [s] at v
    exact w.n.same (Or.inl rfl) (l k _ _ v)
  have v : Function.Surjective g := by
    intro f
    obtain ⟨x,r⟩ := φ.surjective (M.ends f).1
    obtain ⟨y,t⟩ := φ.surjective (M.ends f).2
    have h : M.joins f (φ x) (φ y) := by rw [r,t];exact Or.inl rfl
    obtain ⟨e,j⟩ := w.rev.edge h (w.corr_rev (a _)) (w.corr_rev (a _))
    exact ⟨e,w.m.same (i e x y j) h⟩
  exact ⟨Equiv.ofBijective g ⟨u,v⟩,fun e x y => ⟨i _ _ _,l _ _ _⟩⟩

end TreeFit

structure MapFit (N : Cactus X V E H) (M : Cactus X V' E' J)
    (L : E → ℝ) (R : E' → ℝ) (p : H → ℝ) (q : J → ℝ) extends TreeFit N M L R p q where
  φ : V ≃ V'
  ρ : E ≃ E'
  point : ∀ x, toTreeFit.corr x (φ x)
  ends : ∀ e x y, N.joins e x y ↔ M.joins (ρ e) (φ x) (φ y)

namespace MapFit
variable (w : MapFit N M L R p q)

lemma rev_point (y : V') : w.toTreeFit.rev.corr y (w.φ.symm y) := by
  have a := w.toTreeFit.corr_rev (w.point (w.φ.symm y))
  rwa [Equiv.apply_symm_apply] at a

def rev : MapFit M N R L q p := by
  refine ⟨w.toTreeFit.rev,w.φ.symm,w.ρ.symm,w.rev_point,fun f x y => ?_⟩
  simpa only [Equiv.apply_symm_apply] using (w.ends (w.ρ.symm f) (w.φ.symm x) (w.φ.symm y)).symm

lemma label (α : X) : w.φ (N.leaf α) = M.leaf α :=
  w.toTreeFit.corr_unique (w.point _) (w.toTreeFit.corr_leaf _)

lemma hub (h : H) : w.φ (N.hybrid h) = M.hybrid (w.idx h) :=
  (w.toWiring.hub ((w.point _).2 h (w.n.hub h))).mp rfl

lemma tree {e : E} (k : N.treeEdge e) : M.treeEdge (w.ρ e) := by
  have g : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
  obtain ⟨f,u,v⟩ := w.toTreeFit.bridge (w.point _) (w.point _) g k
  exact w.m.same v ((w.ends _ _ _).mp g) ▸ u

lemma cycle {e : E} : e ∈ N.cycle h ↔ w.ρ e ∈ M.cycle (w.idx h) := by
  have g : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
  have j := (w.ends _ _ _).mp g
  constructor
  · intro s
    have i := w.toTreeFit.coord_cycle (w.point _).1 (show N.cycleAt h _ from ⟨e,s,g.left⟩)
    by_contra b
    have a := w.rev.tree (w.m.cycle_exterior i j.left b)
    change N.treeEdge (w.ρ.symm (w.ρ e)) at a
    rw [Equiv.symm_apply_apply] at a
    exact a h s
  intro s
  have i := w.toTreeFit.rev.coord_cycle (w.point _).1.symm
    (show M.cycleAt (w.idx h) _ from ⟨_,s,j.left⟩)
  change N.cycleAt (w.idx.symm (w.idx h)) _ at i
  rw [Equiv.symm_apply_apply] at i
  exact by_contra fun b => w.tree (w.n.cycle_exterior i g.left b) _ s

lemma exit (h : H) : w.ρ (N.bridge h) = M.bridge (w.idx h) := by
  obtain ⟨x,g⟩ := (w.n.out h).1.join
  have j := (w.ends _ _ _).mp g
  rw [w.hub] at j
  exact w.m.only_exit (w.m.hub _) (w.tree (w.n.out h).2) j.left (w.m.out _).2 (w.m.out _).1

lemma entry (h : H) (u v : Bool)
    (b : (w.k h = 1 ∧ u = v) ∨ (w.k h = -1 ∧ u = !v)) :
    w.ρ (N.incoming h u) = M.incoming (w.idx h) v := by
  have a := w.toWiring.lift_parent h u v b
  have g := (w.ends _ _ _).mp (w.n.parent_join h u)
  rw [w.hub,(w.toWiring.port_eq ((w.point _).2 h (w.n.parent_at h u)) a).mp rfl] at g
  exact w.m.same g (w.m.parent_join _ _)

lemma orient (h : H) :
    ((∀ u, w.ρ (N.incoming h u) = M.incoming (w.idx h) u) ∧ p h = q (w.idx h)) ∨
    ((∀ u, w.ρ (N.incoming h u) = M.incoming (w.idx h) (!u)) ∧ p h = 1 - q (w.idx h)) := by
  rcases w.sign h with ⟨k,s⟩|⟨k,s⟩
  · exact Or.inl ⟨fun u => w.entry h u u (Or.inl ⟨k,rfl⟩),s⟩
  exact Or.inr ⟨fun u => w.entry h u (!u) (Or.inr ⟨k,by simp⟩),s⟩

end MapFit

end
end DistanceMoments
