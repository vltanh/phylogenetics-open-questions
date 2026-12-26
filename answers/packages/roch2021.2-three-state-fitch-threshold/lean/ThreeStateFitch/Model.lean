import ThreeStateFitch.Defs

namespace ThreeStateFitch
open scoped BigOperators
noncomputable section

@[simp] lemma x_next (θ : ℝ) (m : Message) : x (next θ m) =
    (x m)^2+4*x m*y m+2*x m*z m+2*(y m)^2+
      2*θ^2*((d m)^2+2*d m*e m-(e m)^2)/9 := rfl
@[simp] lemma y_next (θ : ℝ) (m : Message) : y (next θ m) =
    2*(x m)^2+(y m)^2+2*y m*z m+2*θ^2*((e m)^2-(d m)^2)/9 := rfl
@[simp] lemma z_next (θ : ℝ) (m : Message) : z (next θ m) =
    6*x m*y m+(z m)^2-4*θ^2*d m*e m/3 := rfl
@[simp] lemma d_next (θ : ℝ) (m : Message) : d (next θ m) =
    2*θ*((x m+2*y m+z m)*d m+(x m+y m)*e m)+
      θ^2*((d m)^2+2*d m*e m+2*(e m)^2)/3 := rfl
@[simp] lemma e_next (θ : ℝ) (m : Message) : e (next θ m) =
    2*θ*(x m*d m+(y m+z m)*e m)-θ^2*(2*(d m)^2+(e m)^2)/3 := rfl

lemma sum_sets (f : StateSet → ℝ) :
    (∑ a, f a) = f .s0+f .s1+f .s2+f .s01+f .s02+f .s12+f .s012 := by
  have h : (Finset.univ : Finset StateSet) =
      {.s0, .s1, .s2, .s01, .s02, .s12, .s012} := by decide
  rw [h]
  simp
  <;> ring

lemma fitch_is_literal (a b : StateSet) :
    elements (fitch a b) =
      if (elements a ∩ elements b).Nonempty then elements a ∩ elements b
      else elements a ∪ elements b := by
  cases a <;> cases b <;> decide

lemma channel_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (i j : Fin 3) :
    0 ≤ channel θ i j := by
  unfold channel
  split_ifs <;> linarith

lemma channel_sum (θ : ℝ) (i : Fin 3) : ∑ j, channel θ i j = 1 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, channel] <;> ring

lemma transport_probability {θ : ℝ} {p : Law} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hp : probabilityLaw p) : probabilityLaw (transport θ p) := by
  constructor
  · intro i a
    exact Finset.sum_nonneg fun j _ => mul_nonneg (channel_nonneg hθ hθ' i j) (hp.1 j a)
  · intro i
    calc
      (∑ a, transport θ p i a) = ∑ j, channel θ i j * ∑ a, p j a := by
        unfold transport
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _ = 1 := by simp [hp.2, channel_sum]

lemma merge_probability {θ : ℝ} {p : Law} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hp : probabilityLaw p) : probabilityLaw (mergeLaw θ p) := by
  have ht := transport_probability hθ hθ' hp
  constructor
  · intro i a
    unfold mergeLaw
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro c _
    split_ifs
    · exact mul_nonneg (ht.1 i b) (ht.1 i c)
    · exact le_rfl
  · intro i
    calc
      (∑ a, mergeLaw θ p i a) =
          ∑ b, ∑ c, transport θ p i b * transport θ p i c := by
        unfold mergeLaw
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        simp
      _ = (∑ b, transport θ p i b) * (∑ c, transport θ p i c) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
      _ = 1 := by rw [ht.2]; norm_num

lemma physical_iff (m : Message) : physical m ↔ probabilityLaw (symmetricLaw m) := by
  constructor
  · rintro ⟨ha, hb, hc, hd, hz, hn⟩
    constructor
    · intro i a
      fin_cases i <;> cases a <;> first
      | simpa [symmetricLaw, elements] using ha
      | simpa [symmetricLaw, elements] using hb
      | simpa [symmetricLaw, elements] using hc
      | simpa [symmetricLaw, elements] using hd
      | simpa [symmetricLaw, elements] using hz
    · intro i
      fin_cases i <;> rw [sum_sets] <;> simp [symmetricLaw, elements] <;>
        nlinarith [hn]
  · rintro ⟨hn, hs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [symmetricLaw, elements] using hn 0 .s0
    · simpa [symmetricLaw, elements] using hn 0 .s1
    · simpa [symmetricLaw, elements] using hn 0 .s01
    · simpa [symmetricLaw, elements] using hn 0 .s12
    · simpa [symmetricLaw, elements] using hn 0 .s012
    · have h := hs 0
      rw [sum_sets] at h
      simp [symmetricLaw, elements] at h
      nlinarith [h]

set_option maxHeartbeats 5200000 in
/-- Exact reduction of literal Fitch merges and independent edge channels. -/
lemma merge_reduction (θ : ℝ) (m : Message) :
    mergeLaw θ (symmetricLaw m) = symmetricLaw (next θ m) := by
  funext i a
  fin_cases i <;> cases a <;>
    simp +decide only [mergeLaw, sum_sets, fitch, if_true, if_false, add_zero, zero_add]
    <;> norm_num [transport, Fin.sum_univ_succ, channel, symmetricLaw, elements, next, x, y, z, d, e]
    <;> ring

lemma initial_law : symmetricLaw initial = leafLaw := by
  funext i a
  fin_cases i <;> cases a <;>
    norm_num [symmetricLaw, leafLaw, elements, initial, x, y, z, d, e] <;> simp +decide

/-- The five-coordinate recurrence is the actual exact-leaf tree experiment. -/
theorem treeLaw_eq (θ : ℝ) (n : ℕ) :
    treeLaw θ n = symmetricLaw (trajectory θ n) := by
  induction n with
  | zero => exact initial_law.symm
  | succ n ih =>
    rw [treeLaw, trajectory, ih, merge_reduction]

lemma physical_next {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : physical m) : physical (next θ m) := by
  rw [physical_iff, ← merge_reduction]
  exact merge_probability hθ hθ' ((physical_iff m).mp hm)

lemma accuracy_formula {m : Message} (hn : 3*x m+3*y m+z m=1) :
    accuracy (symmetricLaw m) = 1/3+(2*d m+e m)/3 := by
  rw [accuracy, sum_sets]
  simp [symmetricLaw, elements]
  nlinarith [hn]

end
end ThreeStateFitch
