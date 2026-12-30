module

public import Bicomb.Supply

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x y c : Labels}

theorem mass_mono_binary (hp : ProbabilityLaw p) (hx : x.Nonempty)
    {f g : Hierarchy → Prop} (hfg : ∀ h, Binary x h → f h → g h) :
    mass p x f ≤ mass p x g := by
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hb : Binary x h
  · by_cases hf : f h
    · simp [hf, hfg h hb hf]
    · by_cases hg : g h <;> simp [hf,hg,(hp x hx).1 h]
  · simp [(hp x hx).2.1 h hb]

theorem tail_congr (he : Exchangeable p) (hx : x.Nonempty)
    (eq : x.card = y.card) (k : ℕ) : tailMass p x k = tailMass p y k := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq x y eq
  rw [Finset.map_eq_image] at hσ
  change x.image σ = y at hσ
  subst y
  rw [tailMass, tailMass, mass, mass, Finset.powerset_image, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective (Finset.image_injective σ.injective)).injOn]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases a : k ≤ cherries h <;> simp [cherries_image, he x hx, a]

theorem tail_subset (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hx : x.Nonempty) (sub : x ⊆ y) (k : ℕ) : tailMass p x k ≤ tailMass p y k := by
  rw [tailMass, ← mass_sample hs hx sub]
  exact mass_mono_binary hp (hx.mono sub) fun h hb h₁ => h₁.trans (cherries_restrict hb sub)

theorem tail_mono (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hx : x.Nonempty)
    (hn : x.card ≤ y.card) (k : ℕ) : tailMass p x k ≤ tailMass p y k := by
  obtain ⟨s, hs', hsize⟩ := Finset.exists_subset_card_eq hn
  rw [tail_congr he hx hsize.symm]
  exact tail_subset hp hs (Finset.card_pos.mp (hsize.symm ▸ Finset.card_pos.mpr hx)) hs' k

theorem deletion_loses_at_most_one {h : Hierarchy} (hb : Binary x h)
    (hc : c ∈ h) (hc2 : c.card = 2) : cherries h ≤ cherries (restrictTree h (x \ c)) + 1 := by
  have hmem : c ∈ Growth.pairs h := Finset.mem_filter.mpr ⟨hc,hc2⟩
  have sub : (Growth.pairs h).erase c ⊆ Growth.pairs (restrictTree h (x \ c)) := by
    intro d hd
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    obtain ⟨hd, hd2⟩ := Finset.mem_filter.mp hmem
    have hdis : Disjoint d c := by
      rcases Growth.laminar hb hd hc with h | h | h
      · exact (hne (Finset.eq_of_subset_of_card_le h (by omega))).elim
      · exact (hne (Finset.eq_of_subset_of_card_le h (by omega)).symm).elim
      exact h
    have hsub := Finset.subset_sdiff.mpr ⟨Growth.below hb hd, hdis⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨d,hd,Finset.inter_eq_left.mpr hsub⟩,Growth.pair_nonempty hmem⟩,hd2⟩
  have e := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hmem] at e
  change (Growth.pairs h).card ≤ (Growth.pairs (restrictTree h (x \ c))).card + 1
  omega

theorem cherry_sum {h : Hierarchy} (hb : Binary x h) :
    (∑ c ∈ x.powersetCard 2, if c ∈ h then (1 : ℝ) else 0) = (cherries h : ℝ) := by
  rw [Finset.sum_boole]
  have e : (x.powersetCard 2).filter (fun c => c ∈ h) = Growth.pairs h := by
    ext a
    simp only [Growth.pairs, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Growth.below hb h.1, h.2⟩, h.1⟩⟩
  rw [e]
  rfl

theorem sum_cherry_mass (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (f : Hierarchy → Prop) :
    (∑ c ∈ x.powersetCard 2, mass p x (fun h => c ∈ h ∧ f h)) =
      expect p x (fun h => if f h then (cherries h : ℝ) else 0) := by
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · by_cases hf : f h
    · simp only [hf, ite_true]
      rw [← cherry_sum hb, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ h <;> simp [hc]
    · simp [hf]
  · simp [(hp x hx).2.1 h hb]

theorem mean_eq_sum (hp : ProbabilityLaw p) (hx : x.Nonempty) :
    meanCherries p x = ∑ c ∈ x.powersetCard 2, mass p x (fun h => c ∈ h) := by
  simpa only [meanCherries, and_true, ite_true] using
    (sum_cherry_mass hp hx (fun _ => True)).symm

theorem mean_nonneg (hp : ProbabilityLaw p) (hx : x.Nonempty) : 0 ≤ meanCherries p x := by
  rw [mean_eq_sum hp hx]
  exact Finset.sum_nonneg fun c _ => (mass_bounds hp hx _).1

end Bicomb
