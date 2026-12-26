module

public import ThresholdCutoff.Geometry

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X E : Type} {s : E → X → Bool} {w : E → ℚ} {a b c e : X}


variable {f : X → Fin 4} {k : E}

theorem local_pair (ha : Around s f k) {i : E} (h : i ≠ k)
    (hi : Splits (s i) a b c e) : f a = f b ∨ f c = f e := by
  obtain ⟨r,hr⟩ := ha.localCut i h
  by_contra! hn
  unfold Splits at hi
  have h₁ := hr a c
  have h₂ := hr b c
  have h₃ := hr a e
  have h₄ := hr b e
  grind

/-- The four branches at a wide edge supply a barrier for closure. -/
theorem edge_barrier {X E : Type} [Fintype E] (s : E → X → Bool) (w : E → ℚ)
    (f : X → Fin 4) (k : E) (depth : ℚ) (ha : Around s f k) (hs : Compatible s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e) :
    Barrier (cutDist s w) depth f := by
  refine ⟨ha.onto,hl,?_⟩
  intro a b c e hd hab hac hbc
  obtain ⟨i,hi⟩ := displayed_cut hw hd
  by_cases he : f c = f e
  · exact .inl he.symm
  right
  unfold Distinct
  obtain ⟨j,_,hj⟩ := ha.branch (f a)
  obtain ⟨l,_,hl⟩ := ha.branch (f b)
  have hoc := hs i j a b e c (by unfold Splits at *; grind)
  have hob := hs i l a b c e hi
  rw [hj,Splits] at hoc
  rw [hl,Splits] at hob
  simp at hoc hob
  grind

variable [DecidableEq E]

theorem exchange_compatible (ha : Around s f k) (hs : Compatible s) :
    Compatible (exchange s f k) := by
  intro i j a b c e hi hj
  by_cases hik : i = k
  · subst i
    simp [exchange] at hi
    by_cases hjk : j = k
    · subst j
      simp [exchange] at hj
      unfold Splits at *
      grind
    rw [exchange,Function.update_of_ne hjk] at hj
    rcases local_pair ha hjk hj with h|h <;> (simp [Splits,crossed,h] at hi)
    grind
  rw [exchange,Function.update_of_ne hik] at hi
  by_cases hjk : j = k
  · subst j; simp [exchange] at hj
    rcases local_pair ha hik hi with h|h <;> (simp [Splits,crossed,h] at hj)
    grind
  rw [exchange,Function.update_of_ne hjk] at hj
  exact hs _ _ _ _ _ _ hi hj

theorem exchange_short (ha : Around s f k)
    (hn : ¬ Distinct (f a) (f b) (f c) (f e))
    (h : Supports s a b c e) : Supports (exchange s f k) a b c e := by
  obtain ⟨i,hi⟩ := h
  by_cases hk : i = k
  · subst i
    rw [ha.central,Splits] at hi
    have hx : ∀ x y, leftSplit f x ≠ leftSplit f y → f x ≠ f y := by
      intro x y hxy he
      simp [leftSplit,he] at hxy
    have ha' : f a ≠ f c := hx a c hi.2.2
    have hb' : f b ≠ f c := hx b c (by grind)
    have hd' : f a ≠ f e := hx a e (by grind)
    have he' : f b ≠ f e := hx b e (by grind)
    have hf : f a = f b ∨ f c = f e := by unfold Distinct at hn; grind
    rcases hf with hf|hf
    · obtain ⟨j,hj,hx⟩ := ha.branch (f a)
      refine ⟨j,?_⟩
      rw [exchange,Function.update_of_ne hj,hx,Splits]
      simp [hf,hb'.symm,he'.symm]
    obtain ⟨j,hj,hx⟩ := ha.branch (f c)
    refine ⟨j,?_⟩
    rw [exchange,Function.update_of_ne hj,hx,Splits]
    simp [hf,hd',he']
  exact ⟨i,by rwa [exchange,Function.update_of_ne hk]⟩

theorem exchange_binary (ha : Around s f k) (hb : BinaryCuts s) :
    BinaryCuts (exchange s f k) := by
  intro a b c e hd
  by_cases h : Distinct (f a) (f b) (f c) (f e)
  · have hc : ∀ i j l t : Fin 4, i ≠ j → i ≠ l → i ≠ t → j ≠ l → j ≠ t → l ≠ t →
        let g : Fin 4 → Bool := fun x => decide (x = 0 ∨ x = 2)
        (g i = g j ∧ g l = g t ∧ g i ≠ g l) ∨
        (g i = g l ∧ g j = g t ∧ g i ≠ g j) ∨
        (g i = g t ∧ g j = g l ∧ g i ≠ g j) := by decide
    have he : exchange s f k k = crossed f := by simp [exchange]
    obtain ⟨ha,hb,hd,he',hf,hg⟩ := h
    rcases hc _ _ _ _ ha hb hd he' hf hg with ht | ht | ht
    · exact .inl ⟨k,he.symm ▸ (show Splits (crossed f) a b c e from ht)⟩
    · exact .inr (.inl ⟨k,by rw [he]; exact ht⟩)
    exact .inr (.inr ⟨k,by rw [he]; exact ht⟩)
  rcases hb _ _ _ _ hd with ht | ht | ht
  · exact .inl (exchange_short ha h ht)
  · exact .inr (.inl (exchange_short ha (by unfold Distinct at *; grind) ht))
  exact .inr (.inr (exchange_short ha (by unfold Distinct at *; grind) ht))

/-- Exchanging the central cut gives a distinct binary topology
that preserves every displayed split below the barrier. -/
theorem nni_witness {X E : Type} [Fintype E] [DecidableEq E]
    (s : E → X → Bool) (w : E → ℚ) (f : X → Fin 4) (k : E) (depth : ℚ)
    (ha : Around s f k) (hs : Compatible s) (hb : BinaryCuts s)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) →
      depth ≤ width (cutDist s w) a b c e) :
    let s' := exchange s f k
    Compatible s' ∧ BinaryCuts s' ∧
    (∀ a b c e, Display (cutDist s w) a b c e →
      width (cutDist s w) a b c e < depth → Display (cutDist s' w) a b c e) ∧
    ∃ a b c e, Display (cutDist s w) a b c e ∧ Display (cutDist s' w) a c b e := by
  have hs' := exchange_compatible ha hs
  refine ⟨hs',exchange_binary ha hb,?_,?_⟩
  · intro a b c e hd hq
    exact cut_display hs' hw hd.1
      (exchange_short ha (fun hn => not_le.mpr hq (hl _ _ _ _ hn)) (displayed_cut hw hd))
  obtain ⟨a,ha'⟩ := ha.onto 0
  obtain ⟨b,hb'⟩ := ha.onto 1
  obtain ⟨c,hc'⟩ := ha.onto 2
  obtain ⟨e,he'⟩ := ha.onto 3
  have hd : Distinct (f a) (f b) (f c) (f e) := by
    rw [ha',hb',hc',he']
    unfold Distinct
    decide
  refine ⟨a,b,c,e,cut_display hs hw (by unfold Distinct at *; grind) ⟨k,?_⟩,
    cut_display hs' hw (by unfold Distinct at *; grind) ⟨k,?_⟩⟩
  · rw [ha.central]
    simp [Splits,leftSplit,ha',hb',hc',he']
  · simp [exchange,Splits,crossed,ha',hb',hc',he']

end ThresholdCutoffProof
