module
public import SmallDuplication.Ports

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b : Fin v} {f : Fin 4 → Fin v}

lemma IsBinaryTree.anchor_exists (g : IsBinaryTree G) (cut : G.adjacent a b)
    (lab : ∀ i, G.label (f i) ≠ none) (i j k : Fin 4) (d : f i ≠ f j)
    (l : Side G a b (f i)) (m : Side G a b (f j)) (r : Side G b a (f k)) :
    ∃ u, IsAnchor G f u ∧ Side G a b u := by
  let cuts := (Finset.univ : Finset (Fin v × Fin v)).filter fun e =>
    G.adjacent e.1 e.2 ∧ Side G e.1 e.2 (f i) ∧ Side G e.1 e.2 (f j) ∧
      ∀ x, Side G e.1 e.2 x → Side G a b x
  let part (e : Fin v × Fin v) := Finset.univ.filter (Side G e.1 e.2)
  have start : (a,b) ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cut, l, m, fun _ h => h⟩
  obtain ⟨⟨u,p⟩, h, minimal⟩ :=
    cuts.exists_min_image (fun e => (part e).card) ⟨_, start⟩
  obtain ⟨e, h₁, h₂, sub⟩ := (Finset.mem_filter.mp h).2
  have hi : u ≠ f i := by
    intro eq
    exact d (eq.symm.trans (g.leaf_single e (eq.symm ▸ lab i) h₂))
  have hj : u ≠ f j := by
    intro eq
    exact d ((g.leaf_single e (eq.symm ▸ lab j) h₁).symm.trans eq)
  obtain ⟨x, ux, px, hx⟩ := g.split e h₁ hi
  obtain ⟨y, uy, py, hy⟩ := g.split e h₂ hj
  have xy : x ≠ y := by
    rintro rfl
    have mem : (x,u) ∈ cuts := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, g.rev ux, hx, hy, fun t ht => sub t (g.inner e ux px ht)⟩
    have ss : part (x,u) ⊂ part (u,p) := by
      refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.inner e ux px (Finset.mem_filter.mp ht).2⟩
      · intro back
        have hu : u ∈ part (u,p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, side_self G u p⟩
        exact g.away (g.rev ux) (Finset.mem_filter.mp (back hu)).2
    exact (not_lt.mpr (minimal _ mem)) (Finset.card_lt_card ss)
  have hk : Side G p u (f k) := g.flip e fun h => g.excl cut (sub _ h) r
  refine ⟨u, ⟨g.branch e ux px, ?_⟩, sub _ (side_self G u p)⟩
  intro w uw
  rcases g.exhaust e ux uy px py xy uw with rfl | rfl | rfl
  · exact ⟨k, hk⟩
  · exact ⟨i, hx⟩
  · exact ⟨j, hy⟩

end SmallDuplication
