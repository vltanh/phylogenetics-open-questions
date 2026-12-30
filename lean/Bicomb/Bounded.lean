module

public import Bicomb.Lower
public import Bicomb.Concentration
public import Bicomb.Singleton

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x : Labels}

theorem bicomb_mean (hp : ProbabilityLaw p) (hb : BicombSupport p) (hx : x.Nonempty) :
    meanCherries p x ≤ 2 := by
  rw [mean_eq_sum hp hx]
  by_cases hn : 3 ≤ x.card
  · rw [cherries_average hp hb hn,bMass]
    linarith [(mass_bounds hp hx (branching x)).2]
  calc
    _ ≤ ∑ _c ∈ x.powersetCard 2, (1 : ℝ) :=
      Finset.sum_le_sum fun c _ => (mass_bounds hp hx _).2
    _ ≤ 2 := by
      rw [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,mul_one]
      obtain h|h|h : x.card = 0 ∨ x.card = 1 ∨ x.card = 2 := by omega
      all_goals norm_num [h,Nat.choose]

theorem giraffe_growth (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hg : AllElimination p) (hgir : 0 < p fiveLabels giraffe) :
    ∃ D : ℕ, 8 ≤ D ∧ ∀ k : ℕ, 0 < k → ∀ x : Labels, D^(2*k) ≤ x.card →
      k * (p fiveLabels giraffe / 4)^2 ≤ meanCherries p x := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4 / p fiveLabels giraffe)
  have hd' : 4 ≤ ((d+8 : ℕ) : ℝ) * p fiveLabels giraffe := by
    have := (div_lt_iff₀ hgir).mp hd
    push_cast
    nlinarith
  exact ⟨d+8,by omega,fun _ hk _ hn =>
    logarithmic_growth hp he (all_sampling hp hg) hg hgir (by omega) hd' hk hn⟩

theorem bounded_support_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hg : AllElimination p) : BoundedMean p ↔ BicombSupport p := by
  refine ⟨?_,fun hb => ⟨2,fun _ hx => bicomb_mean hp hb hx⟩⟩
  rintro ⟨b,hb⟩
  apply (support_iff_giraffe_zero hp he (all_sampling hp hg)).mpr
  by_contra hn
  have hpos := ((hp fiveLabels (by decide)).1 giraffe).lt_of_ne (Ne.symm hn)
  obtain ⟨D,hd,h⟩ := giraffe_growth hp he hg hpos
  obtain ⟨k,hk⟩ := exists_nat_gt (b / (p fiveLabels giraffe / 4)^2)
  have hi : b < ((k+1 : ℕ):ℝ) * (p fiveLabels giraffe / 4)^2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (p fiveLabels giraffe / 4)^2)).mp
    push_cast
    linarith
  let x := Finset.range (D^(2*(k+1)))
  have hx : x.Nonempty := Finset.nonempty_range_iff.mpr (pow_ne_zero _ (by omega))
  exact hi.not_ge ((h _ (by omega : 0 < k+1) x (Finset.card_range _).ge).trans (hb _ hx))

theorem bounded_classification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hg : AllElimination p) :
    BoundedMean p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  rw [bounded_support_iff hp he hg]
  refine ⟨fun hb => (bicomb_pair_iff hp he (all_sampling hp hg) hb).mp (all_implies_pair hg),?_⟩
  rintro (hc | hm)
  · exact fun x hx t ht => comb_support x hx t (by rwa [← hc x hx t])
  · exact fun x hx t ht => marked_support x hx t (by rwa [← hm x hx t])

end Bicomb
