module

public import CoupledClusters.Counting

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}

lemma mem_post : v ∈ post A u ↔ (u, v) ∈ A := by
  constructor
  · intro hv
    obtain ⟨e, he, hsecond⟩ := mem_image.mp hv
    have eq : e = (u, v) := Prod.ext (mem_filter.mp he).2 hsecond
    exact eq ▸ (mem_filter.mp he).1
  · intro huv
    exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨huv, rfl⟩, rfl⟩

@[simp] lemma mem_tips : Sum.inl x ∈ tips X ↔ x ∈ X := by simp [tips]

lemma tip_form (h : v ∈ tips X) : ∃ x ∈ X, v = .inl x := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  exact ⟨_, hx, rfl⟩

lemma tip_post (n : net N X) (hx : x ∈ X) : post N.arcs (.inl x) = ∅ := by
  have hx' := mem_tips.mpr hx
  have d := n.2.2.2.2.2 _ (n.2.1 hx')
  by_cases s : X.card = 1
  · simp only [s, ↓reduceIte, Prod.mk.injEq] at d
    exact card_eq_zero.mp d.2.2.2
  · by_cases r : Sum.inl x = N.root
    · simp only [s, r, ↓reduceIte] at d
      exact (d.1 (r ▸ hx')).elim
    simp only [s, r, hx', ↓reduceIte, Prod.mk.injEq] at d
    exact card_eq_zero.mp d.2

lemma out_le_two (n : net N X) (hv : v ∈ N.vertices) : (post N.arcs v).card ≤ 2 := by
  have d := n.2.2.2.2.2 _ hv
  dsimp only at d
  split_ifs at d <;> simp only [Prod.mk.injEq] at d <;> omega

lemma sub_desc (A : Finset Arc) (X : Finset ℕ) (v : V) : desc A X v ⊆ X := by
  intro x hx
  exact (mem_filter.mp hx).1

lemma mem_desc : x ∈ desc A X v ↔ x ∈ X ∧ reaches A v (.inl x) := mem_filter

lemma on_tip (n : net N X) (s : switching N A) (hx : x ∈ X) :
    desc A X (.inl x) = {x} := by
  ext y
  rw [mem_desc, mem_singleton]
  constructor
  · intro h
    rcases h.2.cases_head with he | ⟨v, hv, _⟩
    · exact (Sum.inl.inj he).symm
    · have hm := mem_post.mpr (s.1 hv)
      simp [tip_post n hx] at hm
  · rintro rfl
    exact ⟨hx, .refl⟩

lemma along (p : reaches A u v) : desc A X v ⊆ desc A X u :=
  fun _ hx => mem_desc.mpr ⟨(mem_desc.mp hx).1, p.trans (mem_desc.mp hx).2⟩

lemma prev_unique (n : net N X) (s : switching N A) (h : (u,v) ∈ A) (j : (w,v) ∈ A) :
    u = w := by
  by_cases hv : v = N.root
  · have hm := mem_pre.mpr (s.1 h)
    simp [hv, card_eq_zero.mp (root_pre_zero n)] at hm
  · have d := s.2 v (arc_vertices n (s.1 h)).2 hv
    exact card_le_one_iff.mp d.le (mem_pre.mpr h) (mem_pre.mpr j)

lemma edge_cut (n : net N X) (s : switching N A) (h : (u,v) ∈ A)
    (p : reaches A v z) (q : reaches A w z) : reaches A w u ∨ reaches A v w := by
  induction p with
  | refl =>
    rcases q.cases_tail with rfl | ⟨a, qa, ha⟩
    · exact Or.inr .refl
    · have := prev_unique n s ha h
      exact Or.inl (this ▸ qa)
  | @tail a b pa hab ih =>
    rcases q.cases_tail with rfl | ⟨c, qc, hc⟩
    · exact Or.inr (pa.tail hab)
    · have := prev_unique n s hc hab
      exact ih (this ▸ qc)

lemma comparable (n : net N X) (s : switching N A) (p : reaches A u z)
    (q : reaches A v z) : reaches A v u ∨ reaches A u v := by
  rcases p.cases_head with rfl | ⟨w, h, hw⟩
  · exact Or.inl q
  exact (edge_cut n s h hw q).imp_right (fun r => .head h r)

lemma height_le {d : V → ℕ} (h : ∀ e ∈ A, d e.1 < d e.2) (p : reaches A u v) :
    d u ≤ d v := by
  induction p with
  | refl => exact le_rfl
  | tail _ h' ih => exact le_trans ih (le_of_lt (h _ h'))

lemma path_antisymm (n : net N X) (s : switching N A) (p : reaches A u v)
    (q : reaches A v u) : u = v := by
  obtain ⟨d, hd⟩ := n.2.2.2.2.1
  rcases p.cases_head with rfl | ⟨w, h, hw⟩
  · rfl
  · have le := height_le (d := d) (fun e he => hd e (s.1 he)) (hw.trans q)
    exact (not_lt_of_ge le (hd _ (s.1 h))).elim

lemma root_reach (n : net N X) (s : switching N A) (hv : v ∈ N.vertices) :
    reaches A N.root v := by
  obtain ⟨d, hd⟩ := n.2.2.2.2.1
  induction v using WellFounded.induction (measure d).wf with
  | h v ih =>
    by_cases r : v = N.root
    · rw [r]
      exact .refl
    have one := s.2 v hv r
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (pre A v).card by omega)
    have e := mem_pre.mp hu
    exact .tail (ih u (hd (u,v) (s.1 e)) (arc_vertices n (s.1 e)).1) e

lemma root_desc (n : net N X) (s : switching N A) : desc A X N.root = X :=
  Subset.antisymm (sub_desc _ _ _) fun _ hx => mem_desc.mpr
    ⟨hx, root_reach n s (n.2.1 (mem_tips.mpr hx))⟩

lemma reach_from_clade (n : net N X) (s : switching N A) (h : desc A X v ⊂ desc A X u)
    (hv : (desc A X v).Nonempty) : reaches A u v := by
  obtain ⟨x, hx⟩ := hv
  have c := comparable n s (mem_desc.mp hx).2 (mem_desc.mp (h.1 hx)).2
  exact c.resolve_right (fun p => h.2 (along p))

lemma same_boundary (n : net N X) (s : switching N A) (h : (u,v) ∈ A)
    (hv : (desc A X v).Nonempty) (lt : desc A X v ⊂ desc A X u)
    (e : desc A X w = desc A X u) : reaches A w u := by
  obtain ⟨x, hx⟩ := hv
  have h' : x ∈ desc A X w := e.symm ▸ lt.1 hx
  exact (edge_cut n s h (mem_desc.mp hx).2 (mem_desc.mp h').2).resolve_right
    (fun p => lt.2 (e ▸ along p))

end
end CoupledClustersChallenge
