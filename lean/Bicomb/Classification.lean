module

public import Bicomb.Observed
public import Bicomb.ShapeSupport
public import Bicomb.MarkedLaw

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p q : Law}

theorem all_implies_pair (h : AllElimination p) : PairElimination p :=
  fun x c hc hp => h x c (Finset.card_pos.mp (by omega)) hp

theorem same_eliminate {x c : Labels} (h : Eliminate q x c)
    (e : ∀ g, p x g = q x g) (e' : ∀ g, p (x \ c) g = q (x \ c) g) : Eliminate p x c := by
  have hm (f : Hierarchy → Prop) : mass p x f = mass q x f := by simp only [mass,e]
  simpa only [Eliminate, hm, e'] using h

theorem same_all (e : SameFamily p q) (h : AllElimination q) : AllElimination p := by
  intro x c hne hc
  exact same_eliminate (h x c hne hc) (e _ (hne.mono hc.1)) (e _ (Finset.sdiff_nonempty.mpr hc.2))

theorem canonical_branching {x : Labels} (hx : 3 ≤ x.card) :
    bMass combLaw x = 0 ∧
    bMass markedLaw x = (x.card.choose 2 : ℝ) * (2 / ((x.card+1).choose 2 : ℝ)) - 1 := by
  have hm := cherries_average marked_probability marked_support hx
  have hc := cherries_average comb_probability comb_support hx
  have lt (c : Labels) (h : c ∈ x.powersetCard 2) : c ⊂ x := by
    obtain ⟨hl, hk⟩ := Finset.mem_powersetCard.mp h
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hl, fun e => by rw [e] at hk; omega⟩
  have e : (∑ c ∈ x.powersetCard 2, mass markedLaw x (fun h => c ∈ h)) =
      ∑ _c ∈ x.powersetCard 2, 2 / ((x.card+1).choose 2 : ℝ) := by
    refine Finset.sum_congr rfl fun c h => ?_
    have h2 := (Finset.mem_powersetCard.mp h).2
    rw [marked_clade_mass x c (by omega) (lt c h), h2]
  have f : (∑ c ∈ x.powersetCard 2, mass combLaw x (fun h => c ∈ h)) =
      ∑ _c ∈ x.powersetCard 2, 1 / (x.card.choose 2 : ℝ) := by
    refine Finset.sum_congr rfl fun c h => ?_
    have h2 := (Finset.mem_powersetCard.mp h).2
    rw [comb_clade_mass x c (by omega) (lt c h), h2]
  rw [e, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard] at hm
  have hpos : (x.card.choose 2 : ℝ) ≠ 0 := by
    have : 0 < x.card.choose 2 := Nat.choose_pos (by omega)
    positivity
  rw [f, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_one_div, div_self hpos] at hc
  constructor <;> linarith

theorem canonical_four :
    bMass combLaw (Finset.range 4) = 0 ∧ bMass markedLaw (Finset.range 4) = 1/5 := by
  have h := canonical_branching (x := Finset.range 4) (by decide)
  norm_num [show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide] at h
  exact h

theorem prefix_identification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p)
    (hq : ProbabilityLaw q) (he' : Exchangeable q)
    (hs' : SamplingConsistent q) (hb' : BicombSupport q) (ge : AllElimination q)
    (N : ℕ) (ht : ∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n))
    (h4 : bMass p (Finset.range 4) = bMass q (Finset.range 4)) : SameThrough p q N := by
  have eq := (profileOf hp he hs hb).determined (profileOf hq he' hs' hb') N h4
    (fun n hn hn' => (residual_zero hp he hs hb hn (ht n hn hn')).trans
      (residual_zero hq he' hs' hb' hn
        (pair_implies_test (all_implies_pair ge) (by rw [Finset.card_range]; omega))).symm)
  intro x hx hn
  obtain ⟨a,b⟩ := eq x.card hn
  have e : x.card = (Finset.range x.card).card := (Finset.card_range _).symm
  apply law_ext_at hp hq he he' hb hb' hx
  · rw [bMass_congr he e, bMass_congr he' e]
    exact a
  · intro i
    rw [sideMass_congr he e, sideMass_congr he' e]
    exact b i

theorem bicomb_prefix (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (N : ℕ) (hn : 7 ≤ N)
    (ht : ∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n)) :
    SameThrough p combLaw N ∨ SameThrough p markedLaw N := by
  rcases (profileOf hp he hs hb).dichotomy
      (residual_zero hp he hs hb (by decide) (ht 6 le_rfl (by omega)))
      (residual_zero hp he hs hb (by decide) (ht 7 (by decide) hn)) with h | h
  · exact Or.inl (prefix_identification hp he hs hb comb_probability comb_exchangeable
      comb_sampling comb_support comb_elimination N ht (h.trans canonical_four.1.symm))
  · exact Or.inr (prefix_identification hp he hs hb marked_probability marked_exchangeable
      marked_sampling marked_support marked_elimination N ht (h.trans canonical_four.2.symm))

theorem bicomb_classification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    (∀ n, 6 ≤ n → RootPairTest p (Finset.range n)) ↔
      SameFamily p combLaw ∨ SameFamily p markedLaw := by
  constructor
  · intro ht
    rcases (profileOf hp he hs hb).dichotomy
        (residual_zero hp he hs hb (by decide) (ht 6 le_rfl))
        (residual_zero hp he hs hb (by decide) (ht 7 (by decide))) with h | h
    · left
      intro x hx
      exact prefix_identification hp he hs hb comb_probability comb_exchangeable
        comb_sampling comb_support comb_elimination x.card (fun n hn _ => ht n hn)
        (h.trans canonical_four.1.symm) x hx le_rfl
    · right
      intro x hx
      exact prefix_identification hp he hs hb marked_probability marked_exchangeable
        marked_sampling marked_support marked_elimination x.card (fun n hn _ => ht n hn)
        (h.trans canonical_four.2.symm) x hx le_rfl
  · intro h n hn
    apply pair_implies_test _ (by rw [Finset.card_range]; omega)
    apply all_implies_pair
    exact h.elim (fun e => same_all e comb_elimination) (fun e => same_all e marked_elimination)

theorem bicomb_pair_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  constructor
  · intro h
    exact (bicomb_classification hp he hs hb).mp fun _ hn =>
      pair_implies_test h (by rw [Finset.card_range]; omega)
  · intro h
    exact all_implies_pair (h.elim (fun e => same_all e comb_elimination)
      (fun e => same_all e marked_elimination))

end Bicomb
