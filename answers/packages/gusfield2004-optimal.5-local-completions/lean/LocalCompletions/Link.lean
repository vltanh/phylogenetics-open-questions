module

public import LocalCompletions.Pairs

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

theorem cross_four {A : Type*} (p q s t : A → Prop)
    (h : Four p q) (k : Four s t) (hw : ∀ x, p x ∧ q x ↔ s x ∧ t x) :
    Four p s ∨ Four p t ∨ Four q s ∨ Four q t := by
  classical
  obtain ⟨⟨x, px, qx⟩, ⟨a, pa, qa⟩, ⟨b, pb, qb⟩, ⟨c, pc, qc⟩⟩ := h
  obtain ⟨_, ⟨d, sd, td⟩, ⟨e, se, te⟩, ⟨f, sf, tf⟩⟩ := k
  have hx := (hw x).mp ⟨px, qx⟩
  by_cases hp : ∀ r, p r → s r
  · exact .inr (.inl ⟨⟨x, px, hx.2⟩, ⟨a, pa, fun ht => qa ((hw a).mpr ⟨hp a pa, ht⟩).2⟩,
      ⟨e, fun he => se (hp e he), te⟩, ⟨f, fun hf => sf (hp f hf), tf⟩⟩)
  by_cases hs : ∀ r, s r → p r
  · exact .inr (.inr (.inl ⟨⟨x, qx, hx.1⟩, ⟨b, qb, fun hb => pb (hs b hb)⟩,
      ⟨d, fun hd => td ((hw d).mp ⟨hs d sd, hd⟩).2, sd⟩, ⟨c, qc, fun hc => pc (hs c hc)⟩⟩))
  push Not at hp hs
  by_cases hz : ∃ z, ¬ p z ∧ ¬ s z
  · obtain ⟨r,sr,pr⟩ := hs
    exact .inl ⟨⟨x, px, hx.1⟩, hp, ⟨r, pr, sr⟩, hz⟩
  have hc (r) (hn : ¬ p r) : ¬ t r := fun ht =>
    hz ⟨r, hn, fun he => hn ((hw r).mpr ⟨he, ht⟩).1⟩
  exact .inr (.inr (.inr ⟨⟨x, qx, hx.2⟩, ⟨b, qb, hc b pb⟩,
    ⟨e, fun he => hz ⟨e, fun hpe => se ((hw e).mp ⟨hpe, he⟩).1, se⟩, te⟩,
    ⟨c, qc, hc c pc⟩⟩))

def agrees (X : Complete R C) (a : R) (i : C) (r : Option R) : Prop :=
  addRoot X r i = X a i

theorem four_agree {X : Complete R C} (a : R) (i j : C) :
    Four (agrees X a i) (agrees X a j) ↔ Conflict X i j := by
  unfold agrees
  exact (four_bits (fun r => addRoot X r i) (fun r => addRoot X r j) _ _).trans
    all_pairs.symm

theorem joint {X : Complete R C} {Q : Set R} {i j : C} {a : R} (ha : a ∈ Q)
    (h : SameWitness X i j Q) (r : Option R) :
    agrees X a i r ∧ agrees X a j r ↔ ∃ b ∈ Q, r = some b := by
  obtain ⟨k, hw⟩ := h
  have p := (hw a).mp ha
  unfold agrees
  rw [← Prod.mk.injEq, p]
  cases r with
  | none => fin_cases k <;> simp [addRoot, required]
  | some r => simpa [addRoot] using (hw r).symm

theorem ofEdge {X : Complete R C} {i j : C} (h : Conflict X i j) :
    Linked X i j := .single h

theorem reverseLink {X : Complete R C} {i j : C} (h : Linked X i j) :
    Linked X j i := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (ofEdge (flipEdge e)).trans ih

theorem cross_link {X : Complete R C} {i j u v : C} {Q : Set R}
    (hi : Conflict X i j) (hu : Conflict X u v)
    (si : SameWitness X i j Q) (su : SameWitness X u v Q) : Linked X i u := by
  obtain ⟨k, hk⟩ := si
  obtain ⟨a, ha⟩ := hi k
  have haQ := (hk a).mpr ha
  have h := cross_four (agrees X a i) (agrees X a j) (agrees X a u) (agrees X a v)
    ((four_agree _ _ _).mpr hi) ((four_agree _ _ _).mpr hu)
    (fun x => (joint haQ ⟨k, hk⟩ x).trans (joint haQ su x).symm)
  simp only [four_agree] at h
  rcases h with e | e | e | e
  · exact ofEdge e
  · exact (ofEdge e).trans (ofEdge (flipEdge hu))
  · exact (ofEdge hi).trans (ofEdge e)
  · exact (ofEdge hi).trans ((ofEdge e).trans (ofEdge (flipEdge hu)))

end LocalCompletions
