import QuartetSampling.Witnesses

namespace QuartetSampling
open Finset

private theorem triple_forced {α : Type*} [DecidableEq α]
    {T q : Finset α} {a b c : α}
    (hT : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haq : a ∈ q) (hbq : b ∈ q) (hcq : c ∈ q) : T ⊆ q := by
  have hsub : ({a,b,c} : Finset α) ⊆ T := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  have hcard : ({a,b,c} : Finset α).card = 3 := by simp [hab,hac,hbc]
  have heq : ({a,b,c} : Finset α) = T :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←heq]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨haq,hbq,hcq⟩

/-- A variable cherry cannot alter a quartet that misses the third leaf of its triple. -/
theorem cherry_redundant {k : ℕ} (cfg : Configuration k) (i : Fin k)
    {q : Finset (Taxon k)} {a b c d : Taxon k}
    (haq : a ∈ q) (hbq : b ∈ q) (hcq : c ∈ q) (hdq : d ∈ q)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hmiss : ¬triple i ⊆ q)
    (h : Separates (cherry cfg i) a b c d) : Separates (triple i) a b c d := by
  rcases h with h | h
  · obtain ⟨ha,hb,_,_⟩ := h
    have haT := cherry_subset cfg i ha
    have hbT := cherry_subset cfg i hb
    refine Or.inl ⟨haT,hbT,?_,?_⟩
    · intro hcT
      exact hmiss (triple_forced (card_triple i) haT hbT hcT hab hac hbc haq hbq hcq)
    · intro hdT
      exact hmiss (triple_forced (card_triple i) haT hbT hdT hab had hbd haq hbq hdq)
  · obtain ⟨hc,hd,_,_⟩ := h
    have hcT := cherry_subset cfg i hc
    have hdT := cherry_subset cfg i hd
    refine Or.inr ⟨hcT,hdT,?_,?_⟩
    · intro haT
      exact hmiss (triple_forced (card_triple i) hcT hdT haT hcd hac.symm had.symm hcq hdq haq)
    · intro hbT
      exact hmiss (triple_forced (card_triple i) hcT hdT hbT hcd hbc.symm hbd.symm hcq hdq hbq)

theorem triple_mem_backbone {k : ℕ} (i : Fin k) : triple i ∈ backbone k := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- All quartet split observations factor through the configurations of witnessed triples. -/
theorem observations_depend_on_witnesses {k : ℕ}
    (cfg cfg' : Configuration k) (q : Finset (Taxon k))
    (hagree : ∀ i, triple i ⊆ q → cfg i = cfg' i) :
    Observation cfg q = Observation cfg' q := by
  funext a b c d
  apply propext
  suffices hforward : ∀ (c₁ c₂ : Configuration k),
      (∀ i, triple i ⊆ q → c₁ i = c₂ i) →
      Observation c₁ q a b c d → Observation c₂ q a b c d by
    exact ⟨hforward cfg cfg' hagree, hforward cfg' cfg (fun i hi => (hagree i hi).symm)⟩
  intro c₁ c₂ hcc hobs
  obtain ⟨haq,hbq,hcq,hdq,hab,hac,had,hbc,hbd,hcd,s,hs,hsep⟩ := hobs
  refine ⟨haq,hbq,hcq,hdq,hab,hac,had,hbc,hbd,hcd,?_⟩
  rcases Finset.mem_union.mp hs with hs | hs
  · exact ⟨s,Finset.mem_union_left _ hs,hsep⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    by_cases hi : triple i ⊆ q
    · have heq : cherry c₁ i = cherry c₂ i := by simp [cherry,hcc i hi]
      refine ⟨cherry c₂ i,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),?_⟩
      simpa [heq] using hsep
    · exact ⟨triple i,Finset.mem_union_left _ (triple_mem_backbone i),
        cherry_redundant c₁ i haq hbq hcq hdq hab hac had hbc hbd hcd hi hsep⟩

/-- Changing a single unseen pendant resolution leaves every sampled quartet unchanged. -/
theorem unseen_update {k m : ℕ} (cfg : Configuration k)
    (sample : Fin m → Finset (Taxon k)) (i : Fin k) (r : Fin 3)
    (hmiss : ∀ t, ¬triple i ⊆ sample t) :
    (fun t => Observation (Function.update cfg i r) (sample t)) =
      (fun t => Observation cfg (sample t)) := by
  funext t
  apply observations_depend_on_witnesses
  intro j hj
  have hji : j ≠ i := by intro h; subst j; exact hmiss t hj
  simp [Function.update_of_ne hji]

end QuartetSampling
