module
public import SmallDuplication.Ports

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}

variable {f : Fin 4 → Fin v}

private lemma three_distinct {s : Finset (Fin v)} {i j k : Fin v} (hc : s.card = 3)
    (hs : ∀ w ∈ s, w = i ∨ w = j ∨ w = k) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have small : ∀ l m, (∀ w ∈ s, w = l ∨ w = m) → False := by
    intro l m h
    have sub : s ⊆ {l,m} := by simpa [Finset.subset_iff] using h
    have le := Finset.card_le_card sub
    have hi := Finset.card_insert_le l ({m} : Finset (Fin v))
    rw [Finset.card_singleton] at hi
    omega
  refine ⟨?_,?_,?_⟩
  · rintro rfl; exact small i k (by grind)
  · rintro rfl; exact small i j (by grind)
  · rintro rfl; exact small i j (by grind)

/-- Each anchor on the near side separates the near leaves and the far endpoint. -/
lemma IsBinaryTree.trident (g : IsBinaryTree G) (cut : G.adjacent a b)
    (lab : ∀ i, G.label (f i) ≠ none) (i j : Fin 4)
    (others : ∀ k, k = i ∨ k = j ∨ Side G b a (f k))
    (anchor : IsAnchor G f u) (near : Side G a b u) :
    ∃ l m t, G.adjacent u l ∧ G.adjacent u m ∧ G.adjacent u t ∧
      Side G l u (f i) ∧ Side G m u (f j) ∧ Side G t u b ∧
      l ≠ m ∧ l ≠ t ∧ m ≠ t := by
  have neq : ∀ k, u ≠ f k := by
    intro k eq
    exact lab k (eq ▸ anchor.1)
  obtain ⟨l,hl,sl⟩ := g.port (neq i)
  obtain ⟨m,hm,sm⟩ := g.port (neq j)
  obtain ⟨t,ht,st⟩ := g.port (show u ≠ b by rintro rfl; exact g.away cut near)
  refine ⟨l,m,t,hl,hm,ht,sl,sm,st,three_distinct (s := neighbours G u) ?_ ?_⟩
  · simp [g.degree,anchor.1]
  intro w hw
  rw [mem_neighbours] at hw
  obtain ⟨k,hk⟩ := anchor.2 w hw
  rcases others k with rfl|rfl|far
  · exact .inl (g.port_unique hw hl hk sl)
  · exact .inr (.inl (g.port_unique hw hm hk sm))
  exact .inr (.inr (g.port_unique hw ht hk (g.nested (g.rev cut) ht near st far)))

lemma IsBinaryTree.anchor_unique (g : IsBinaryTree G) (cut : G.adjacent a b)
    (lab : ∀ i, G.label (f i) ≠ none) (i j : Fin 4)
    (others : ∀ k, k = i ∨ k = j ∨ Side G b a (f k))
    (anc : IsAnchor G f u) (near : Side G a b u)
    (anc' : IsAnchor G f z) (near' : Side G a b z) : u = z := by
  by_contra d
  obtain ⟨l,m,t,hl,hm,ht,sl,sm,st,d1,d2,d3⟩ := g.trident cut lab i j others anc near
  obtain ⟨l',m',t',hl',hm',ht',sl',sm',st',d1',d2',d3'⟩ :=
    g.trident cut lab i j others anc' near'
  obtain ⟨p,ep,sp⟩ := g.port d
  obtain ⟨q,eq,sq⟩ := g.port (Ne.symm d)
  have sep : ∀ {w r s}, G.adjacent u r → G.adjacent z s →
      Side G r u w → Side G s z w → p = r ∨ q = s := by
    intro w r s er es hr hs
    by_contra! h
    exact g.excl eq (g.inner eq es h.2 hs)
      (g.nested ep eq sp sq (g.inner ep er h.1 hr))
  have := sep hl hl' sl sl'
  have := sep hm hm' sm sm'
  have := sep ht ht' st st'
  grind

end SmallDuplication
