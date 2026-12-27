module

public import TransversalRooting.Addresses

@[expose] public section

namespace TransversalRooting


/-- The minimizers are precisely the away-side taxa. -/
theorem attachment_minimizers_identify_split {L : Type*} (away : Set L)
    (depth : L → ℝ) (rootDepth : ℝ)
    (hnonempty : ∃ x, x ∈ away)
    (hequal : ∀ x, x ∈ away → depth x = rootDepth)
    (hstrict : ∀ x, x ∉ away → depth x < rootDepth) :
    ∀ x, x ∈ away ↔ ∀ y, attenuation (depth x) ≤ attenuation (depth y) := by
  intro x
  constructor
  · intro hx y
    rw [hequal _ hx]
    unfold attenuation
    apply Real.exp_le_exp.mpr
    by_cases hy : y ∈ away
    · rw [hequal _ hy]
    linarith [hstrict _ hy]
  intro h
  by_contra hn
  obtain ⟨y, hy⟩ := hnonempty
  have hh := Real.exp_le_exp.mp (h y)
  rw [hequal _ hy] at hh
  linarith [hstrict _ hn]

private lemma distinct_cones {L : Type*} (path : L → Address) (h : Branching path)
    (e f : Address) (x : L) (hf : f <+: path x) (he : e <+: f)
    (heq : ∀ y, e <+: path y → f <+: path y) : e = f := by
  by_contra hn
  obtain ⟨b, hb⟩ := direction_proper _ _ he hn
  have hne : e ≠ path x := fun h' => hn (he.eq_of_length_le (h' ▸ hf.length_le))
  obtain ⟨y, hy⟩ := h e x (he.trans hf) hne (!b)
  have hy' := heq y ((List.prefix_append _ _).trans hy)
  have := (direction_child e _ b).mpr (((direction_child _ _ _).mp hb).trans hy')
  rw [(direction_child e _ _).mpr hy] at this
  cases b <;> simp at this

/-- Every realized edge of a binary piece is determined by the minimizing terminals. -/
theorem piece_unique {L : Type*} (path : L → Address) (h : Branching path)
    (e : Address) (hv : ∃ x, e <+: path x) (d : Address → ℝ) (hd : IncreasingTo e d) :
    ∀ f : Address, (∀ x, f <+: path x ↔ ∀ y,
      attenuation (d (sharedPath e (path x))) ≤ attenuation (d (sharedPath e (path y)))) ↔
      f = e := by
  have H : ∀ x, e <+: path x ↔ ∀ y,
      attenuation (d (sharedPath e (path x))) ≤ attenuation (d (sharedPath e (path y))) := by
    apply attachment_minimizers_identify_split {x | e <+: path x}
      (fun x => d (sharedPath e (path x))) (d e) hv
    · intro x hx
      obtain ⟨hp, _, hh⟩ := shared_spec e (path x)
      have hp' := hh e (by simp) hx
      rw [hp.eq_of_length_le hp'.length_le]
    intro x hx
    obtain ⟨hp, ht, _⟩ := shared_spec e (path x)
    exact hd _ _ hp (by simp) (fun he => hx (he ▸ ht))
  intro f
  constructor
  · intro hh
    obtain ⟨x, hx⟩ := hv
    have hf := (hh x).mpr ((H x).mp hx)
    rcases List.prefix_or_prefix_of_prefix hf hx with hef | hfe
    · exact distinct_cones path h f e x hx hef (fun y z => (H y).mpr ((hh y).mp z))
    exact (distinct_cones path h e f x hf hfe (fun y z => (hh y).mpr ((H y).mp z))).symm
  rintro rfl
  exact H

/-- Directions at cycle nodes determine the unique root piece in the incidence graph.
Connectedness suffices when each reported direction decreases the distance to a candidate. -/
theorem incidence_unique {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (cycles : Set V) (nextPiece : V → V) (a b : V)
    (ha : ∀ c, G.Adj a c → c ∈ cycles)
    (h1 : ∀ c ∈ cycles, G.dist (nextPiece c) a < G.dist c a)
    (h2 : ∀ c ∈ cycles, G.dist (nextPiece c) b < G.dist c b) :
    a = b := by
  obtain ⟨p, h⟩ := hG.exists_walk_length_eq_dist a b
  cases p with
  | nil => rfl
  | @cons _ c _ hc p =>
    have hca := SimpleGraph.dist_eq_one_iff_adj.mpr hc.symm
    have hl := h1 c (ha c hc)
    rw [hca] at hl
    have hnext : nextPiece c = a := hG.dist_eq_zero_iff.mp (by omega)
    have hr := h2 c (ha c hc)
    rw [hnext] at hr
    rw [SimpleGraph.Walk.length_cons] at h
    have := SimpleGraph.dist_le p
    omega

end TransversalRooting
