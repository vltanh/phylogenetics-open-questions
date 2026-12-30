module

public import Bicomb.PairGrowth
public import Bicomb.Bounded

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
variable {p : Law} {x : Labels}

theorem pair_logarithmic (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) (k : ℕ) (hn : D^k ≤ x.card) :
    k * (p fiveLabels giraffe / 28) ≤ meanCherries p x := by
  induction k generalizing x with
  | zero =>
    simpa using mean_nonneg hp (Finset.card_pos.mp (by simpa using hn : 0 < x.card))
  | succ k ih =>
    rw [pow_succ'] at hn
    have hpos : 0 < D := by omega
    have hn' := pow_pos hpos k
    let y := Finset.range (D^k)
    have hy : y.card = D^k := Finset.card_range _
    have hyne := Finset.card_pos.mp (by omega : 0 < y.card)
    have hx : 8 ≤ x.card := hd.trans ((Nat.le_mul_of_pos_right D hn').trans hn)
    have hmul : 3 * y.card ≤ x.card := by
      rw [hy]
      exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ D)).trans hn
    have hscale : 4 * (y.card:ℝ) ≤ x.card * p fiveLabels giraffe := by
      rw [hy]
      calc
        _ ≤ (D * p fiveLabels giraffe) * (D^k : ℕ) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        _ = (↑(D * D^k) : ℝ) * p fiveLabels giraffe := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hgir.le
    push_cast
    linarith [ih hy.ge, pair_growth_step hp he hs hg hgir hyne hx hmul hscale]

theorem pair_bounded_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) : BoundedMean p ↔ BicombSupport p := by
  refine ⟨?_, fun hb => ⟨2,fun _ hx => bicomb_mean hp hb hx⟩⟩
  rintro ⟨b,hb⟩
  apply (support_iff_giraffe_zero hp he hs).mpr
  by_contra hne
  have hgir := ((hp fiveLabels (by decide)).1 giraffe).lt_of_ne (Ne.symm hne)
  obtain ⟨d,hd⟩ := exists_nat_gt (4 / p fiveLabels giraffe)
  have hd' : 4 ≤ ((d+8:ℕ):ℝ) * p fiveLabels giraffe := by
    have := (div_lt_iff₀ hgir).mp hd
    push_cast
    nlinarith
  obtain ⟨k,hk⟩ := exists_nat_gt (b / (p fiveLabels giraffe / 28))
  let x := Finset.range ((d+8)^k)
  have hx : x.Nonempty := Finset.nonempty_range_iff.mpr (pow_ne_zero _ (by omega))
  have h := pair_logarithmic hp he hs hg hgir (by omega) hd' k (Finset.card_range _).ge
  exact ((div_lt_iff₀ (by positivity : 0 < p fiveLabels giraffe / 28)).mp hk).not_ge
    (h.trans (hb x hx))

theorem pair_bounded_classification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) :
    BoundedMean p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  rw [pair_bounded_iff hp he hs hg]
  refine ⟨fun hb => (bicomb_pair_iff hp he hs hb).mp hg, ?_⟩
  rintro (hc | hm)
  · exact fun x hx t ht => comb_support x hx t (by rwa [← hc x hx t])
  · exact fun x hx t ht => marked_support x hx t (by rwa [← hm x hx t])

end Bicomb
