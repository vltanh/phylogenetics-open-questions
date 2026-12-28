module

public import DistanceMoments.Common
public import DistanceMoments.Isometry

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

variable {F : Switch H → X × X → List E} {G : Switch J → X × X → List E'}
    {φ : V ≃ V'} {ρ : E ≃ E'} {ι : H ≃ J}

lemma TreeFit.concordant (w : TreeFit N M L R p q) : N.Concordant M L R p q := by
  obtain ⟨φ,a⟩ := w.bijection
  obtain ⟨ρ,b⟩ := w.permute a
  let m : MapFit N M L R p q := ⟨w,φ,ρ,a,b⟩
  exact ⟨φ,ρ,m.idx,m.label,m.ends,fun _ _ => m.cycle,m.hub,m.exit,m.orient,m.move,m.length⟩

omit [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E'] in
lemma recode_switch (d : ∀ h,
    ((∀ u, ρ (N.incoming h u) = M.incoming (ι h) u) ∧ p h = q (ι h)) ∨
    ((∀ u, ρ (N.incoming h u) = M.incoming (ι h) (!u)) ∧ p h = 1 - q (ι h))) :
    ∃ t : Switch H ≃ Switch J,
      (∀ s e, N.retained s e ↔ M.retained (t s) (ρ e)) ∧
      ∀ s, weight p s = weight q (t s) := by
  classical
  let C (h) := (∀ u, ρ (N.incoming h u) = M.incoming (ι h) u) ∧ p h = q (ι h)
  let f (h : H) (b : Bool) := if C h then b else !b
  have a (i : H) (b : Bool) : f i (f i b) = b := by unfold f;split <;> simp
  let t : Switch H ≃ Switch J :=
    ⟨fun s j => f (ι.symm j) (s (ι.symm j)),fun s i => f i (s (ι i)),
      fun s => funext fun i => by simp [a],fun s => funext fun j => by simp [a]⟩
  have u (s) (i) : t s (ι i) = f i (s i) := by simp [t]
  refine ⟨t,fun s e => ?_,fun s => Fintype.prod_equiv ι _ _ (fun h => ?_)⟩
  · have l (h) : ρ (N.incoming h (!(s h))) = M.incoming (ι h) (!(t s (ι h))) := by
      rw [u]
      unfold f
      split
      next v => exact v.1 _
      next v => exact ((d h).resolve_left v).1 _
    constructor
    · intro k j
      obtain ⟨h,rfl⟩ := ι.surjective j
      rw [← l]
      exact ρ.injective.ne (k h)
    exact fun k h v => k (ι h) ((congrArg ρ v).trans (l h))
  rw [u]
  by_cases k : C h
  · rw [show f h (s h) = s h from ite_eq_left k,k.2]
  rw [show f h (s h) = !(s h) from ite_eq_right k]
  cases s h <;> simp [((d h).resolve_left k).2]

omit [Fintype H] [Fintype J] [Fintype E'] in
lemma equal_cost (n : N.valid) (u : N.DisplayPaths F) (v : M.DisplayPaths G)
    (b : ∀ α, φ (N.leaf α) = M.leaf α)
    (r : ∀ e x y, N.joins e x y ↔ M.joins (ρ e) (φ x) (φ y))
    (s : Switch H) (t : Switch J) (g : ∀ e, N.retained s e ↔ M.retained t (ρ e))
    (xy : X × X) :
    displayMetric (R ∘ ρ) F s xy = displayMetric R G t xy := by
  rw [displayMetric,displayMetric,list_cost (u s xy).1.nodup,list_cost (v t xy).1.nodup]
  refine Finset.sum_equiv ρ (fun e => ?_) (fun _ _ => rfl)
  simp only [List.mem_toFinset]
  by_cases z : N.retained s e
  · obtain ⟨U,c⟩ := n.retained_cut z
    let W := U ∘ φ.symm
    have l (f) (a : f ∈ G t xy) : M.crosses W f ↔ f = ρ e := by
      obtain ⟨i,rfl⟩ := ρ.surjective f
      have j : N.joins i (N.ends i).1 (N.ends i).2 := Or.inl rfl
      rw [((r _ _ _).mp j).cross,EmbeddingLike.apply_eq_iff_eq,
        ← c i ((g i).mpr ((v t xy).2 _ a)),j.cross]
      simp [W]
    rw [(u s xy).1.single (e := e) (U := U) (fun f a => c f ((u s xy).2 _ a)),
      (v t xy).1.single l,← b,← b]
    simp [W]
  exact iff_of_false (fun a => z ((u s xy).2 _ a)) (fun a => z ((g e).mpr ((v t xy).2 _ a)))

omit [Fintype E'] in
lemma Cactus.Concordant.law (w : N.Concordant M L R p q) (n : N.valid)
    (u : N.DisplayPaths F) (v : M.DisplayPaths G) (f : Metric X → ℝ) :
    expect p (fun s => f (displayMetric L F s)) =
      expect q (fun s => f (displayMetric R G s)) := by
  classical
  obtain ⟨φ,ρ,ι,b,r,_,_,_,d,z,k⟩ := w
  obtain ⟨t,i,j⟩ := recode_switch d
  have y : R ∘ ρ = L + N.Transfer z := funext k
  have g (s) : displayMetric L F s = displayMetric R G (t s) := by
    funext xy
    rw [← equal_cost n u v b r _ _ (i s),y,metric_add,n.no_cost u,add_zero]
  exact Fintype.sum_equiv t _ _ fun s => by simp only [g,j]

/-- `thm:network` Unrooted graph, hybrid parameters and length fibers across unknown skeletons. -/
theorem Proof.network {X V E H V' E' J : Type}
    [Fintype E] [DecidableEq E] [Fintype H] [Fintype E'] [DecidableEq E'] [Fintype J]
    (N : Cactus X V E H) (M : Cactus X V' E' J) (n : N.valid) (m : M.valid)
    (L : E → ℝ) (R : E' → ℝ) (l : ∀ e, 0 < L e) (r : ∀ e, 0 < R e)
    (F : Switch H → X × X → List E) (G : Switch J → X × X → List E')
    (u : N.DisplayPaths F) (v : M.DisplayPaths G)
    (p : H → ℝ) (q : J → ℝ) (hp : Interior p) (hq : Interior q) :
    (mean p (displayMetric L F) = mean q (displayMetric R G) ∧
      ∀ Q, moments p (displayMetric L F) Q = moments q (displayMetric R G) Q) ↔
    N.Concordant M L R p q := by
  refine ⟨?_,fun w => law_moments (w.law n u v)⟩
  rintro ⟨a,b⟩
  obtain ⟨w⟩ := wire n m l r hp hq u v b
  exact (TreeFit.mk w (w.metric u v a)).concordant

end
end DistanceMoments
