module

public import Bicomb.Outside
public import Bicomb.Least
public import Bicomb.Classification

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x y : Labels}

theorem disjoint_least (p : Law) (x : Labels) (m : ℕ) (f : Labels → Hierarchy → Prop) :
    mass p x (fun h => ∃ c ∈ candidates x m, leastBranch x c h ∧ f c h) =
      ∑ c ∈ candidates x m, mass p x (fun h => leastBranch x c h ∧ f c h) := by
  unfold mass
  rw [Finset.sum_comm (s := candidates x m)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases e : ∃ c ∈ candidates x m, leastBranch x c h ∧ f c h
  · rw [ite_eq_left e]
    obtain ⟨c,hc,hl,hf⟩ := e
    rw [Finset.sum_eq_single_of_mem c hc (by
      intro d _ hn
      exact ite_eq_right fun he => hn (leastBranch_unique he.1 hl)), ite_eq_left ⟨hl,hf⟩]
  · rw [ite_eq_right e]
    exact (Finset.sum_eq_zero fun c hc => ite_eq_right fun h => e ⟨c,hc,h⟩).symm

theorem tail_lower (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hx : x.Nonempty) (hy : y.Nonempty) (k : ℕ) :
    mass p x (ample x y.card) * tailMass p y k ≤ tailMass p x (k+1) := by
  have e := disjoint_least p x y.card (fun _ _ => True)
  simp only [and_true] at e
  calc
    _ ≤ mass p x (fun h => ∃ c ∈ candidates x y.card, leastBranch x c h ∧
        k ≤ cherries (restrictTree h (x \ c))) := by
      change mass p x (ample x y.card) = _ at e
      rw [e, Finset.sum_mul, disjoint_least p x y.card
        (fun c h => k ≤ cherries (restrictTree h (x \ c)))]
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨_,hcx,hsize⟩ := Finset.mem_filter.mp hc
      rw [leastBranch_factor hp hs hg hcx (fun t => k ≤ cherries t)]
      exact mul_le_mul_of_nonneg_left (tail_mono hp he hs hy hsize k) (mass_bounds hp hx _).1
    _ ≤ _ := by
      refine mass_mono_binary hp hx fun h hb ⟨_,_,hl,ht⟩ => ?_
      exact le_trans (Nat.succ_le_succ ht) (branch_cherries hb hl.2.2.1 hl.2.1)

/-- A positive labelled giraffe probability gives a geometric lower bound on
cherry tails at geometric sample sizes. -/
theorem tail_geometric (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) (k : ℕ)
    (hn : D^k ≤ x.card) : (p fiveLabels giraffe / 4)^k ≤ tailMass p x k := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hn
    simpa [tailMass] using (hp x (Finset.card_pos.mp hn)).2.2.ge
  | succ k ih =>
    rw [pow_succ'] at hn
    have hm : 0 < D^k := by have : 0 < D := by omega
                            positivity
    have h8 : 8 ≤ x.card := hd.trans ((Nat.le_mul_of_pos_right D hm).trans hn)
    let z := Finset.range x.card
    let y := Finset.range (D^k)
    have hz : z.card = x.card := Finset.card_range _
    have hy : y.card = D^k := Finset.card_range _
    have hq : quartetLabels ⊆ z := by
      exact Finset.Subset.trans (show quartetLabels ⊆ Finset.range 8 by decide) (Finset.range_mono h8)
    have b : 4 * (y.card : ℝ) ≤ z.card * p fiveLabels giraffe := by
      rw [hz, hy]
      calc
        _ ≤ (D * p fiveLabels giraffe) * (D^k : ℕ) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        _ = (↑(D * D^k) : ℝ) * p fiveLabels giraffe := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hgir.le
    have hxn : x.Nonempty := Finset.card_pos.mp (by omega)
    have hzn : z.Nonempty := Finset.card_pos.mp (by omega)
    have hyn : y.Nonempty := Finset.card_pos.mp (by omega)
    rw [tail_congr he hxn hz.symm, pow_succ']
    exact le_trans (mul_le_mul (ample_probability hp he hs hq y.card (by omega) hgir b)
      (ih hy.ge) (by positivity) (mass_bounds hp hzn _).1) (tail_lower hp he hs hg hzn hyn k)

/-- A finite-size lower bound of logarithmic order. -/
theorem logarithmic_growth (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : AllElimination p)
    (hgir : 0 < p fiveLabels giraffe) {D : ℕ} (hd : 8 ≤ D)
    (hD : 4 ≤ D * p fiveLabels giraffe) {k : ℕ} (hk : 0 < k)
    (hn : D^(2*k) ≤ x.card) :
    k * (p fiveLabels giraffe / 4)^2 ≤ meanCherries p x := by
  have h8 : 8 ≤ x.card := hd.trans ((Nat.le_self_pow (by omega : 2*k ≠ 0) D).trans hn)
  exact mean_of_tail hp hs (all_implies_pair hg) (by omega) hk
    (tail_geometric hp he hs hg hgir hd hD (2*k) hn)

end Bicomb
