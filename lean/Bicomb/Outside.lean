module

public import Bicomb.TailBound
public import Bicomb.LeastWitness

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x : Labels}

/-- Candidate least clades leaving at least m tips outside. -/
def candidates (x : Labels) (m : ℕ) :=
  x.powerset.filter fun c => c ⊂ x ∧ m ≤ (x \ c).card

def ample (x : Labels) (m : ℕ) (h : Hierarchy) :=
  ∃ c ∈ candidates x m, leastBranch x c h

def outside (x : Labels) (h : Hierarchy) : Labels :=
  (x \ quartetLabels).filter fun a => restrictTree h (insert a quartetLabels) = giraffeAt a

theorem count_outside {h : Hierarchy} (hb : Binary x h) (hq : quartetLabels ⊆ x) (m : ℕ) :
    ((outside x h).card : ℝ) ≤ (m : ℝ) + x.card * (if ample x m h then 1 else (0 : ℝ)) := by
  by_cases hA : ample x m h
  · have e : (outside x h).card ≤ x.card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    simp only [hA, ite_true, mul_one]
    exact_mod_cast e.trans (Nat.le_add_left x.card m)
  simp only [hA, ite_false, mul_zero, add_zero]
  norm_cast
  by_contra! e
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_le m |>.trans_lt e)
  obtain ⟨ha,hg⟩ := Finset.mem_filter.mp ha
  obtain ⟨c, hc, _⟩ := leastBranch_of_giraffe hb hq ha hg
  have sub : outside x h ⊆ x \ c := by
    intro b bh
    obtain ⟨bh, hg⟩ := Finset.mem_filter.mp bh
    obtain ⟨d, hd, hh⟩ := leastBranch_of_giraffe hb hq bh hg
    exact leastBranch_unique hd hc ▸ hh
  exact hA ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc.1.1, hc.1,
    e.le.trans (Finset.card_le_card sub)⟩, hc⟩

theorem outside_expect (he : Exchangeable p) (hs : SamplingConsistent p)
    (hq : quartetLabels ⊆ x) :
    expect p x (fun h => ((outside x h).card : ℝ)) =
      ((x \ quartetLabels).card : ℝ) * p fiveLabels giraffe := by
  simp only [outside, ← Finset.sum_boole]
  rw [expect_sum p x _ (fun a h => if restrictTree h (insert a quartetLabels) =
    giraffeAt a then 1 else 0)]
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  rw [← giraffe_relabel he hn, ← hs x _ (by simp) (Finset.insert_subset ha hq)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hg : restrictTree h (insert a quartetLabels) = giraffeAt a <;> simp [hg]

theorem ample_bound (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hq : quartetLabels ⊆ x) (m : ℕ) :
    ((x \ quartetLabels).card : ℝ) * p fiveLabels giraffe ≤
      (m : ℝ) + x.card * mass p x (ample x m) := by
  have hx : x.Nonempty := (show quartetLabels.Nonempty by decide).mono hq
  have a : (∑ u ∈ x.powerset.powerset, p x u) = 1 := by
    simpa only [mass, ite_true] using (hp _ hx).2.2
  rw [← outside_expect he hs hq]
  calc
    _ ≤ expect p x (fun h => (m : ℝ) + x.card * (if ample x m h then 1 else (0 : ℝ))) := by
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hb : Binary x h
      · exact mul_le_mul_of_nonneg_left (count_outside hb hq m) ((hp x hx).1 _)
      · simp [(hp x hx).2.1 h hb]
    _ = _ := by
      simp only [expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, a, one_mul,
        mass, Finset.mul_sum, mul_ite, mul_zero, mul_one]
      simp [mul_comm]

theorem ample_probability (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hq : quartetLabels ⊆ x) (m : ℕ)
    (hn : 8 ≤ x.card) (hg : 0 < p fiveLabels giraffe)
    (hm : 4 * (m : ℝ) ≤ x.card * p fiveLabels giraffe) :
    p fiveLabels giraffe / 4 ≤ mass p x (ample x m) := by
  have a := ample_bound hp he hs hq m
  rw [Finset.card_sdiff_of_subset hq, show quartetLabels.card = 4 by decide,
    Nat.cast_sub (by omega : 4 ≤ x.card), Nat.cast_ofNat] at a
  have hn' : (8 : ℝ) ≤ x.card := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < x.card by linarith)
  nlinarith

end Bicomb
