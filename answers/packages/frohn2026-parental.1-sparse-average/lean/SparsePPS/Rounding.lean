module

public import SparsePPS.Lift
public import SparsePPS.Threshold

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {N : Network} {x y v u h t : ℕ}

variable {b : Bool} {a : ℕ → Bool → ℚ} {p : ℕ → ℚ}

namespace Round

def denominator (N : Network) (p : ℕ → ℚ) := ∏ u ∈ upper N, (p u).den

lemma available (N : Network) (p : ℕ → ℚ) : (range (denominator N p)).Nonempty := by
  exact nonempty_range_iff.mpr (ne_of_gt (prod_pos fun _ _ => Rat.den_pos _))

lemma on_grid (hp : ReducedFeasible N false p) (hv : v ∈ upper N) :
    grid (denominator N p) (p v) :=
  to_grid (hp.1 v hv).1 (hp.1 v hv).2.1 (dvd_prod_of_mem (fun u => (p u).den) hv)

lemma half_valid (hp : ReducedFeasible N false p) {d i : ℕ} (hi : i ∈ range d) :
    ReducedFeasible N false (half d i ∘ p) := by
  constructor
  · intro v _
    simp only [Function.comp_apply]
    rcases values d i (p v) with he|he|he <;> rw [he] <;> norm_num
  intro v hv hl
  rw [Function.comp_apply, hp.2 v hv hl]
  split
  · exact half_one (mem_range.mp hi)
  exact half_zero (mem_range.mp hi)

lemma bit_valid (hp : ReducedFeasible N false p) {d i : ℕ} (hi : i ∈ range d) :
    ReducedFeasible N true (bit d i ∘ p) := by
  constructor
  · intro v _
    simp only [Function.comp_apply, bit]
    split <;> norm_num
  intro v hv hl
  rw [Function.comp_apply, hp.2 v hv hl]
  split
  · exact bit_one (mem_range.mp hi)
  exact bit_zero d i

lemma upper_mean {d : ℕ} (q : ℕ → ℚ → ℚ) (hm : ∀ i, Monotone (q i))
    (he : ∀ v ∈ upper N, (∑ i ∈ range d, q i (p v)) = d * p v) :
    (∑ i ∈ range d, UpperCost N (q i ∘ p)) = d * UpperCost N p := by
  unfold UpperCost
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e hh => ?_
  obtain ⟨_, hu, hv⟩ := mem_filter.mp hh
  exact sum_abs d q hm (he _ hu) (he _ hv)

lemma fitch_le (hp : ReducedFeasible N false p) {f : ℚ} (hf : FitchMinimum N f) :
    f ≤ UpperCost N p := by
  let d := denominator N p
  obtain ⟨i,hi,hc⟩ := exists_le_of_sum_le (f := fun i => UpperCost N (bit d i ∘ p))
    (g := fun _ => UpperCost N p) (available N p)
    (by rw [upper_mean (bit d) (bit_mono d) (fun _ hv => sum_bit (on_grid hp hv))]
        simp [d])
  exact (hf.2 _ (bit_valid hp hi)).trans hc

lemma penalty_mean (hg : Valid N) (hp : ReducedFeasible N false p) (hh : h ∈ hybrids N) :
    let d := denominator N p
    (∑ i ∈ range d, penalty N (half d i ∘ p) h) = d * penalty N p h := by
  obtain ⟨u,v,hn,he⟩ := card_eq_two.mp (hybrid_iff.mp hh).2
  have hu : u ∈ parents N h := he.symm ▸ mem_insert_self _ _
  have hv : v ∈ parents N h := by rw [he]; simp
  have hgu := on_grid hp (hg.above_hybrid hh (parents_iff.mp hu).2)
  have hgv := on_grid hp (hg.above_hybrid hh (parents_iff.mp hv).2)
  let d := denominator N p
  have h₁ := sum_pos (grid_flip hgu) hgv
  have h₂ := sum_pos hgv (grid_flip hgu)
  simp only [flip] at h₁ h₂
  have hr (x y : ℚ) : 1 - (x+y) = 1-x-y := by ring
  have hr' (x y : ℚ) : x+y-1 = y-(1-x) := by ring
  simp only [penalty, he, sum_insert (notMem_singleton.mpr hn), sum_singleton, Function.comp_apply,
    sum_add_distrib, mul_add, hr, hr']
  split_ifs <;> simp only [sum_const_zero, mul_zero, h₁, h₂]

lemma round_le (hg : Valid N) (hp : ReducedFeasible N false p) :
    ∃ q, ReducedFeasible N false q ∧
      (∀ v ∈ upper N, q v = 0 ∨ q v = (1/2 : ℚ) ∨ q v = 1) ∧
      ReducedCost N q ≤ ReducedCost N p := by
  let d := denominator N p
  obtain ⟨i,hi,hc⟩ := exists_le_of_sum_le (f := fun i => ReducedCost N (half d i ∘ p))
    (g := fun _ => ReducedCost N p) (available N p) (by
      simp only [reduced_eq, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [upper_mean (half d) (half_mono d) (fun _ hv => sum_half (on_grid hp hv)),
        sum_comm (s := range (denominator N p)) (t := hybrids N), mul_sum]
      exact add_le_add le_rfl (le_of_eq (sum_congr rfl fun _ hh => penalty_mean hg hp hh)))
  exact ⟨_, half_valid hp hi, fun v _ => values d i (p v), hc⟩

end Round

end SparsePPS
