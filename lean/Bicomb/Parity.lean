module

public import Bicomb.ParityTree
public import Bicomb.AllocationPositive
public import Bicomb.Singleton

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x c : Labels}

theorem alternating_mass (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (hn : 2 ≤ c.card) (ho : Odd c.card) (f : Hierarchy → Prop) :
    ∑ a ∈ c.powerset.erase c, (-1:ℝ)^a.card *
        mass p x (fun h => (a.Nonempty ∧ leastOf a c h) ∧ f h) =
      2 * mass p x (fun h => c ∈ h ∧ f h) := by
  unfold mass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · by_cases hf : f h
    · have e := congrArg (· * p x h) (alternating_proper hb hn ho)
      simpa only [Finset.sum_mul, ite_mul, zero_mul, hf, and_true, mul_ite, mul_zero] using e
    · simp [hf]
  · simp [(hp x hx).2.1 _ hb]

/-- For an odd group, the tests on proper subgroups determine the joint law
of the clade event and its complementary restriction. -/
theorem odd_elimination (hp : ProbabilityLaw p) (he : Exchangeable p) (hs : SamplingConsistent p)
    (hc : c.Nonempty) (ho : Odd c.card) (hcx : c ⊂ x)
    (hg : ∀ a ⊂ c, a.Nonempty → ∀ y ⊆ x, a ⊂ y → Eliminate p y a) :
    Eliminate p x c := by
  by_cases h₁ : c.card = 1
  · exact hp.singleton_elimination hs h₁ hcx
  have hn : 2 ≤ c.card := by have := Finset.card_pos.mpr hc; omega
  have hx := hc.mono hcx.1
  have hr := Finset.sdiff_nonempty.mpr hcx.2
  refine ⟨clade_positive hp he hs hc hcx.1, fun t => ?_⟩
  have uncond := alternating_mass hp hx hn ho (fun _ => True)
  simp only [and_true] at uncond
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← alternating_mass hp hx hn ho (fun h => restrictTree h (x \ c) = t),
    ← mul_assoc, ← uncond, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ha
  have hac := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hmem,hne⟩
  by_cases hna : a.Nonempty
  · have eq := project_least_at hp hs (hg a hac hna) hna hcx hr
      (Finset.Subset.refl _) (fun h => h = t)
    simp only [hna, true_and, hp.mass_at hr] at eq ⊢
    rw [eq, mul_assoc]
  · simp [hna, mass]

/-- Only even-sized subgroups of the designated clade and subsamples of the
given label set are required. -/
theorem elimination_from_even_subsets (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : c.Nonempty) (hcx : c ⊂ x)
    (hg : ∀ y ⊆ x, ∀ a ⊆ c, a.Nonempty → Even a.card → a ⊂ y → Eliminate p y a) :
    Eliminate p x c := by
  induction c using Finset.strongInductionOn generalizing x with
  | _ c ih =>
    by_cases h : Even c.card
    · exact hg x (Finset.Subset.refl _) c (Finset.Subset.refl _) hc h hcx
    refine odd_elimination hp he hs hc (Nat.not_even_iff_odd.mp h) hcx ?_
    intro a hac ha y hy hay
    exact ih a hac ha hay fun z hz b hb => hg z (hz.trans hy) b (hb.trans hac.1)

theorem all_iff_even (hp : ProbabilityLaw p) (he : Exchangeable p) (hs : SamplingConsistent p) :
    AllElimination p ↔ EvenElimination p := by
  refine ⟨fun hg x c hc _ => hg x c hc, fun hg _ _ hc hcx => ?_⟩
  exact elimination_from_even_subsets hp he hs hc hcx fun y _ a _ => hg y a

theorem pair_prefix_triple (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (N : ℕ) (hg : PairsThrough p N) (x c : Labels)
    (hx : x.card ≤ N)
    (hn : c.card = 3) (hcx : c ⊂ x) : Eliminate p x c := by
  refine elimination_from_even_subsets hp he hs (Finset.card_pos.mp (by omega)) hcx ?_
  intro y hy a hac ha hev
  have hlu := Finset.card_le_card hac
  have hpos := Finset.card_pos.mpr ha
  obtain ⟨k,hk⟩ := hev
  exact hg y a ((Finset.card_le_card hy).trans hx) (by omega)

theorem pair_implies_triple (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) (x c : Labels)
    (hn : c.card = 3) (hcx : c ⊂ x) : Eliminate p x c := by
  exact pair_prefix_triple hp he hs x.card (fun y a _ => hg y a) x c le_rfl hn hcx

theorem even_prefix_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (N : ℕ) :
    GroupsThrough p N ↔
      ∀ x c : Labels, x.card ≤ N → c.Nonempty → Even c.card → c ⊂ x → Eliminate p x c := by
  constructor
  · exact fun h x c hx hc _ => h x c hx hc
  · intro ht x c hx hc hcx
    exact elimination_from_even_subsets hp he hs hc hcx fun y hy a _ =>
      ht y a ((Finset.card_le_card hy).trans hx)

end Bicomb
