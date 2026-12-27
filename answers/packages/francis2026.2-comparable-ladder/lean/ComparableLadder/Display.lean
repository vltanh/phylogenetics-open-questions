module

public import ComparableLadder.LadderPath

set_option autoImplicit false

@[expose] public section

namespace ComparableLadder.Net

variable {N : Net} {x y z i j k : ℕ} {S : Set ℕ}

private lemma rank_bound (h : N.path S x y)
    (inc : ∀ u v, N.edge u v → N.rank u < N.rank v) : N.rank x ≤ N.rank y := by
  induction h with
  | refl => exact le_rfl
  | step _ e _ ih => exact ih.trans (inc _ _ e).le

theorem display_terminal (N : Net) (x y z : ℕ) :
    (¬ N.displays x y x) ∧ (¬ N.displays x y y) ∧
      (N.displays x x z ↔ ¬ N.visible x z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨_,_,a,b,_⟩
    exact b.last a.last
  · rintro ⟨_,_,a,_,c⟩
    exact c.last a.last
  · rintro ⟨_,S,a,b,_⟩ h
    exact b.last (h S a)
  · intro h
    unfold visible at h
    push Not at h
    obtain ⟨S,a,b⟩ := h
    exact ⟨x,S,a,.refl b,.refl b⟩

theorem display_paired_step (N : Net) (inc : ∀ u v, N.edge u v → N.rank u < N.rank v)
    (x y z : ℕ) (hy : N.rank y < N.rank x) (hz : N.rank z < N.rank x) :
    N.displays x y z ↔ ∃ i, N.edge i x ∧ N.displays i y z := by
  constructor
  · rintro ⟨w,S,c,a,b⟩
    have h : w ≠ x := fun e => hy.not_ge (e ▸ rank_bound b inc)
    obtain ⟨i,p,e⟩ := a.back h
    exact ⟨i,e,w,S,c,p,b⟩
  rintro ⟨i,e,w,S,c,a,b⟩
  let T := S ∩ {v | N.rank v < N.rank x}
  have h : Sᶜ ⊆ Tᶜ := fun _ k l => k l.1
  exact ⟨w,T,c.bound fun _ u v => ⟨u.last,lt_of_le_of_lt (rank_bound v inc) hz⟩,
    (a.mono h).step e (fun t => lt_irrefl (N.rank x) t.2),b.mono h⟩

theorem display_excluded_step (N : Net) (inc : ∀ u v, N.edge u v → N.rank u < N.rank v)
    (x y z : ℕ) (hx : N.rank x < N.rank z) (hy : N.rank y < N.rank z) (nz : N.root ≠ z) :
    N.displays x y z ↔ ∃ i, N.edge i z ∧ N.displays x y i := by
  constructor
  · rintro ⟨w,S,c,a,b⟩
    obtain ⟨i,p,e⟩ := c.back nz
    exact ⟨i,e,w,S,p,a,b⟩
  rintro ⟨i,e,w,S,c,a,b⟩
  let T := insert z S
  have keep (u : ℕ) (p : N.path Sᶜ w u) (h : N.rank u < N.rank z) :
      N.path Tᶜ w u := by
    apply p.bound
    intro v s t hv
    rcases hv with hz|hs
    · exact h.not_ge (hz ▸ rank_bound t inc)
    exact s.last hs
  exact ⟨w,T,(c.mono (Set.subset_insert _ _)).step e (Set.mem_insert _ _),
    keep x a hx,keep y b hy⟩

end ComparableLadder.Net
