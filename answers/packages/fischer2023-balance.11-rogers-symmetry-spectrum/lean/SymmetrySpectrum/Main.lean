module

public import SymmetrySpectrum.TreeFacts
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

@[expose] public section
namespace SymmetrySpectrum

/-- An unequal join with a perfect block increases both counts by one. -/
theorem attach_counts (t : Tree) (k : ℕ) (ne : leaves t ≠ 2^k) :
    j (.fork t (perfect k)) = j t + 1 ∧
      sni (.fork t (perfect k)) = sni t + 1 := by
  have different : ¬ Same t (perfect k) := fun h => ne (h.leaves_eq.trans (perfect_leaves k))
  simp [j, sni, symmetryCost, perfect_leaves, ne, different, perfect_zero]

/-- Once a spine is heavier than every remaining block, attach them one at a time. -/
theorem extend_spine (xs : List ℕ) (t : Tree) (spine : PerfectSpine t)
    (powers : ∀ x ∈ xs, Power x) (small : ∀ x ∈ xs, x < leaves t) :
    ∃ u : Tree, leaves u = leaves t + xs.sum ∧
      j u = j t + xs.length ∧ sni u = sni t + xs.length ∧ PerfectSpine u := by
  induction xs generalizing t with
  | nil => exact ⟨t, by simp, by simp, by simp, spine⟩
  | cons x xs ih =>
      obtain ⟨k, power⟩ := powers x (by simp)
      have smallx := small x (by simp)
      let stem := Tree.fork t (perfect k)
      have stemSize : leaves stem = leaves t + x := by simp [stem, leaves, perfect_leaves, power]
      have changeCounts := attach_counts t k (by rw [← power]; exact ne_of_gt smallx)
      obtain ⟨u, hu, hj, hs, shape⟩ := ih stem (PerfectSpine.attach spine k)
        (fun a ha => powers a (List.mem_cons_of_mem x ha))
        (fun a ha => by rw [stemSize]; have lo := small a (List.mem_cons_of_mem x ha); omega)
      refine ⟨u, ?_, ?_, ?_, shape⟩
      · rw [hu, stemSize, List.sum_cons, Nat.add_assoc]
      · rw [hj, changeCounts.1, List.length_cons]; omega
      · rw [hs, changeCounts.2, List.length_cons]; omega

theorem spine_from_blocks (xs : List ℕ) (powers : ∀ a ∈ xs, Power a) (varied : Varied xs) :
    ∃ t : Tree, leaves t = xs.sum ∧ j t + 1 = xs.length ∧
      sni t = j t ∧ PerfectSpine t := by
  obtain ⟨a, b, rest, order, smaller, bound⟩ := largest_first xs varied
  have powers' (x : ℕ) (hx : x ∈ a :: b :: rest) : Power x :=
    powers x (order.mem_iff.mpr hx)
  obtain ⟨k, ak⟩ := powers' a (by simp)
  obtain ⟨r, br⟩ := powers' b (by simp)
  let stem := Tree.fork (perfect k) (perfect r)
  have stemSize : leaves stem = a+b := by simp [stem, leaves, perfect_leaves, ak, br]
  have charts := attach_counts (perfect k) r (by rw [perfect_leaves, ← ak, ← br]; omega)
  have jstem : j stem = 1 := by simp [stem, charts.1, perfect_zero]
  have sstem : sni stem = 1 := by simp [stem, charts.2, perfect_zero]
  obtain ⟨u, hu, ju, su, shape⟩ := extend_spine rest stem (PerfectSpine.attach (PerfectSpine.block k) r)
    (fun x hx => powers' x (by simp [hx]))
    (fun x hx => by
      have top := bound x hx
      have pos := power_pos ⟨r, br⟩
      omega)
  have leq := order.length_eq
  have sum := order.sum_eq
  simp only [List.length_cons, List.sum_cons] at leq sum
  exact ⟨u, by omega, by omega, by omega, shape⟩

theorem three_power_blocks (r : ℕ) :
    ∃ xs : List ℕ, (∀ a ∈ xs, Power a) ∧ xs.sum = 2^(r+2) ∧ xs.length = 3 ∧ Varied xs := by
  have small : (2:ℕ)^r < 2^(r+1) := by
    rw [pow_succ, Nat.mul_two]
    have pos : 0 < (2:ℕ)^r := by positivity
    omega
  refine ⟨[2^(r+1), 2^r, 2^r], ?_, ?_, rfl, ⟨2^(r+1), by simp, 2^r, by simp, ne_of_gt small⟩⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨r+1, rfl⟩
    · exact ⟨r, rfl⟩
    · exact ⟨r, rfl⟩
  · simp only [List.sum_cons, List.sum_nil, Nat.add_zero, pow_succ, Nat.mul_two]

/-- Every supported value has a single witness for both indices on one perfect-block spine. -/
theorem common_witness (n v : ℕ) (positive : 0 < n) (adm : admissible n v) :
    ∃ t : Tree, leaves t = n ∧ j t = v ∧ sni t = v ∧ PerfectSpine t := by
  obtain ⟨low, high, missing⟩ := adm
  by_cases p : Power n
  · obtain ⟨k, rfl⟩ := p
    by_cases zero : v = 0
    · exact ⟨perfect k, perfect_leaves k, (perfect_zero k).1.trans zero.symm,
        (perfect_zero k).2.trans zero.symm, .block k⟩
    · have neq : v ≠ 1 := fun h => missing ⟨⟨k, rfl⟩, h⟩
      have vk : 2 ≤ v := by omega
      have big : 2 ≤ k := by
        by_contra! lt
        interval_cases k <;> norm_num at high <;> omega
      let r := k - 2
      have idx : k = r + 2 := by dsimp [r]; omega
      obtain ⟨xs, powers, sum, len, vxs⟩ := three_power_blocks r
      rw [← idx] at sum
      obtain ⟨ys, p', s', l', v'⟩ := grow_blocks xs powers vxs (v+1) (by omega) (by omega)
      obtain ⟨t, size, jsize, same, shape⟩ := spine_from_blocks ys p' v'
      exact ⟨t, by omega, by omega, by omega, shape⟩
  · obtain ⟨xs, powers, sum, len, vxs⟩ := initial_blocks n positive p
    have strict : v+1 < n := by
      have not1 : n ≠ 1 := fun e => p ⟨0, e⟩
      omega
    obtain ⟨ys, p', s', l', v'⟩ := grow_blocks xs powers vxs (v+1) (by omega) (by omega)
    obtain ⟨t, size, jsize, same, shape⟩ := spine_from_blocks ys p' v'
    exact ⟨t, by omega, by omega, by omega, shape⟩

theorem bounded_value {t : Tree} {v : ℕ} (lo : j t ≤ v) (hi : v ≤ sni t) :
    admissible (leaves t) v :=
  ⟨(lower_j t).trans lo, hi.trans (upper_sni t), fun ⟨p, one⟩ => excluded_one p lo hi one⟩

/-- Both individual ranges are equal and have the stated single exceptional value. -/
theorem equal_spectra (n v : ℕ) (positive : 0 < n) :
    ((∃ t : Tree, leaves t = n ∧ j t = v) ↔ admissible n v) ∧
    ((∃ t : Tree, leaves t = n ∧ sni t = v) ↔ admissible n v) := by
  constructor
  · constructor
    · rintro ⟨t, rfl, rfl⟩
      exact bounded_value le_rfl (j_le_sni t)
    · intro h
      obtain ⟨t, hn, hj, _, _⟩ := common_witness n v positive h
      exact ⟨t, hn, hj⟩
  · constructor
    · rintro ⟨t, rfl, rfl⟩
      exact bounded_value (j_le_sni t) le_rfl
    · intro h
      obtain ⟨t, hn, _, hs, _⟩ := common_witness n v positive h
      exact ⟨t, hn, hs⟩

theorem intermediate_spectrum (φ : Tree → Tree → ℕ) (between : Between φ)
    (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ tally φ t = v) ↔ admissible n v := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    exact bounded_value (between_bounds between t).1 (between_bounds between t).2
  · intro h
    obtain ⟨t, size, hj, hs, _⟩ := common_witness n v positive h
    have b := between_bounds between t
    exact ⟨t, size, by omega⟩

/-- One tree simultaneously realizes the target for every statistic bounded by the indices. -/
theorem simultaneous_spectrum (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ PerfectSpine t ∧ j t = v ∧ sni t = v ∧
        ∀ f : Tree → ℕ, (∀ u : Tree, j u ≤ f u ∧ f u ≤ sni u) → f t = v) ↔ admissible n v := by
  constructor
  · rintro ⟨t, rfl, _, rfl, _, _⟩
    exact bounded_value le_rfl (j_le_sni t)
  · intro h
    obtain ⟨t, size, hj, hs, shape⟩ := common_witness n v positive h
    refine ⟨t, size, shape, hj, hs, ?_⟩
    intro f bounds
    have b := bounds t
    omega

theorem sandwiched_spectrum (f : Tree → ℕ) (bound : ∀ t : Tree, j t ≤ f t ∧ f t ≤ sni t)
    (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ f t = v) ↔ admissible n v := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    exact bounded_value (bound t).1 (bound t).2
  · intro h
    obtain ⟨t, size, hj, hs, _⟩ := common_witness n v positive h
    have b := bound t
    exact ⟨t, size, by omega⟩

theorem spectrum_mem (n v : ℕ) : v ∈ spectrum n ↔ admissible n v := by
  by_cases w : weight n = 1
  · have p := (power_iff_weight_one n).mpr w
    simp [spectrum, admissible, w, p, and_comm]
  · have p : ¬ Power n := fun p => w ((power_iff_weight_one n).mp p)
    simp [spectrum, admissible, w, p]

theorem card_spectrum (n : ℕ) (size : 2 ≤ n) :
    (spectrum n).card = n - weight n - (if weight n = 1 ∧ 4 ≤ n then 1 else 0) := by
  have pos := weight_pos n (by omega)
  unfold spectrum
  by_cases w : weight n = 1
  · by_cases big : 4 ≤ n
    · have member : 1 ∈ Finset.Icc (weight n-1) (n-2) := by
        simp only [Finset.mem_Icc]; omega
      rw [ite_eq_left w, Finset.card_erase_of_mem member, Nat.card_Icc, ite_eq_left ⟨w,big⟩]
      omega
    · have notmem : 1 ∉ Finset.Icc (weight n-1) (n-2) := by
        have p := (power_iff_weight_one n).mpr w
        have h3 : ¬ Power 3 := by
          intro h
          have eq := (power_iff_weight_one 3).mp h
          revert eq
          decide
        have two : n = 2 := by
          have ne : n ≠ 3 := by rintro rfl; exact h3 p
          omega
        simp [two]
      rw [ite_eq_left w, Finset.erase_eq_of_notMem notmem, Nat.card_Icc]
      simp [w, big]
      omega
  · simp only [w, false_and, ite_false, Nat.sub_zero, Nat.card_Icc]
    omega

theorem spectrum_four : spectrum 4 = {0, 2} := by decide +kernel

end SymmetrySpectrum
