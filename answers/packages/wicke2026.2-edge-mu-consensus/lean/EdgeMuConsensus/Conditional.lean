module

public import EdgeMuConsensus.Model

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusProof

open EdgeMuConsensusDraft
open Finset
open scoped Classical

lemma member_value {P X : Type*} [DecidableEq P] (counts : P → X → ℕ)
    (separated : ∀ p q, p ≠ q → ∀ x, 0 < counts p x → counts q x = 0)
    (p : P) (x : X) (h : 0 < counts p x) (s : Finset P) :
    0 < ∑ q ∈ s, counts q x ↔ p ∈ s := by
  by_cases hp : p ∈ s
  · rw [sum_eq_single_of_mem p hp (fun q _ hq => separated p q (Ne.symm hq) x h)]
    exact iff_of_true h hp
  · rw [sum_eq_zero (fun q hq => separated p q (by rintro rfl; exact hp hq) x h)]
    simp [hp]

theorem invariant_entry_sum {P X : Type*} [Fintype P] [DecidableEq P]
    (leafCounts : P → X → ℕ) (hybrid : P) (x : X) :
    (∑ p, (if p = hybrid then 2 else 1) * leafCounts p x) =
      2 * leafCounts hybrid x + ∑ p ∈ Finset.univ.erase hybrid, leafCounts p x := by
  rw [← add_sum_erase _ _ (mem_univ hybrid)]
  simp only
  congr 1
  exact sum_congr rfl fun p hp => by simp [(mem_erase.mp hp).1]

theorem suffix_vector_injective {P X : Type*} [DecidableEq P]
    (counts : P → X → ℕ) (hybrid : X → ℕ)
    (supports : ∀ p, ∃ x, 0 < counts p x)
    (separated : ∀ p q, p ≠ q → ∀ x, 0 < counts p x → counts q x = 0) :
    Function.Injective (suffixVector counts hybrid) := by
  intro a b hab
  ext p
  obtain ⟨x,hx⟩ := supports p
  have e := congrFun hab x
  simp only [suffixVector, add_right_inj] at e
  rw [← member_value counts separated p x hx a, ← member_value counts separated p x hx b, e]

theorem integer_multiplicity_increment (m target : ℕ) :
    |((m + 1 : ℕ) : ℚ) - target| - |(m : ℚ) - target| =
      if m < target then -1 else 1 := by
  push_cast
  split
  · rename_i h
    have hi : (m : ℚ) + 1 ≤ target := by exact_mod_cast (show m+1 ≤ target by omega)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rename_i h
    have hi : (target : ℚ) ≤ m := by exact_mod_cast (show target ≤ m by omega)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem additive_profile_loss {K I : Type*} [Fintype K] [Fintype I] [DecidableEq K]
    (w : I → ℚ) (input : I → K → ℕ) (background : K → ℕ) (selected : Finset K) :
    profileLoss w input (bump background selected) =
      profileLoss w input background + ∑ key ∈ selected, increase w input background key := by
  have one (i : I) (k : K) :
      w i * |(bump background selected k : ℚ) - input i k| =
      w i * |(background k : ℚ) - input i k| +
        if k ∈ selected then
          (w i - 2 * (if background k < input i k then w i else 0)) else 0 := by
    by_cases h : k ∈ selected
    · simp only [bump, ite_eq_left h]
      have he := integer_multiplicity_increment (background k) (input i k)
      replace he := congrArg (w i * ·) he
      split at he <;> rename_i he' <;> simp only [he', ↓reduceIte] <;> nlinarith
    · simp [bump,h]
  unfold profileLoss increase
  simp only [mul_sum,one,sum_add_distrib,sum_ite_mem,univ_inter]
  rw [sum_comm (s := univ) (t := selected)]
  simp only [sum_sub_distrib]

theorem chain_subset_recurrence {P : Type*} [DecidableEq P]
    (cost : Finset P → ℚ) (value : Finset P → ℚ)
    (hOpt : ∀ ports, optimalChain cost ports (value ports))
    (ports : Finset P) (hPorts : ports.Nonempty) :
    (∀ p ∈ ports, value ports ≤ cost ports + value (ports.erase p)) ∧
    ∃ p ∈ ports, value ports = cost ports + value (ports.erase p) := by
  have f (p) (hp : p ∈ ports) : value ports ≤ cost ports + value (ports.erase p) := by
    obtain ⟨xs,⟨nd,he⟩,hv⟩ := (hOpt (ports.erase p)).1
    have hn : p ∉ xs := by rw [← List.mem_toFinset, he]; simp
    have hr : realizes ports (p::xs) := by
      simp [realizes, nd, he, hn, insert_erase hp]
    simpa only [chainCost, hr.2, hv] using (hOpt ports).2 _ hr
  refine ⟨f,?_⟩
  obtain ⟨xs,⟨nd,he⟩,hv⟩ := (hOpt ports).1
  cases xs with
  | nil => simp at he; simp [← he] at hPorts
  | cons p xs =>
    have hp : p ∈ ports := by simp [← he]
    have hr : realizes (ports.erase p) xs := by
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
      simp [realizes,← he, ht, erase_insert (show p ∉ xs.toFinset by simpa using hn)]
    refine ⟨p,hp,le_antisymm (f p hp) ?_⟩
    rw [chainCost, he] at hv
    rw [← hv]
    exact add_le_add le_rfl ((hOpt _).2 _ hr)

theorem complementary_paths_optimal {P : Type*} [DecidableEq P]
    (cost : Finset P → ℚ) (value : Finset P → ℚ)
    (hOpt : ∀ ports, optimalChain cost ports (value ports))
    (ports bestSide : Finset P) (_hSide : bestSide ⊆ ports)
    (hBest : ∀ side ⊆ ports, value bestSide + value (ports \ bestSide) ≤
      value side + value (ports \ side)) :
    ∃ a b : List P,
      realizes bestSide a ∧ realizes (ports \ bestSide) b ∧
      ∀ side ⊆ ports, ∀ left right,
        realizes side left → realizes (ports \ side) right →
          chainCost cost a + chainCost cost b ≤
            chainCost cost left + chainCost cost right := by
  obtain ⟨a,ha,ea⟩ := (hOpt bestSide).1
  obtain ⟨b,hb,eb⟩ := (hOpt (ports \ bestSide)).1
  refine ⟨a,b,ha,hb,fun side h l r hl hr => ?_⟩
  rw [ea,eb]
  exact (hBest side h).trans (add_le_add ((hOpt _).2 _ hl) ((hOpt _).2 _ hr))

theorem variable_hybrid_loss_not_separable :
    ¬ ∃ outer inner : Fin 2 → ℚ,
      ∀ a b, nestedLoss a b = outer a + inner b := by
  rintro ⟨a,b,h⟩
  have e := h 0 0
  have f := h 0 1
  have g := h 1 0
  have k := h 1 1
  norm_num [nestedLoss] at e f g k
  linarith

end EdgeMuConsensusProof
