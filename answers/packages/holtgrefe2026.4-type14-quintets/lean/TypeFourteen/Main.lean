module

public import TypeFourteen.Defs

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen

lemma positive_complement (p : Inheritance) (hp : positive p) : positive (complement p) := by
  intro i
  have h := hp i
  unfold complement
  constructor <;> linarith

lemma complement_twice (p : Inheritance) : complement (complement p) = p := by
  funext i
  simp [complement]

lemma mixed_pair {a b c d : ℝ} (hb : 0 < b) (h : a*b = c*d)
    (k : (1-a)*b = (1-c)*d) : a = c := by
  have eq : b = d := by linarith
  rw [← eq] at h
  exact mul_right_cancel₀ hb.ne' h

/-- Theorem 1. The ratio of a two-left and a one-left switch determines the
    missing inheritance probability. Taken together, mixed masses identify
    all three probabilities relative to the indicated direction. -/
lemma identify_from_positive (p z : Inheritance) (hp : positive p)
    (h : ∀ s, mixed s → switchMass p s = switchMass z s) : p = z := by
  have h1 := h ![true,true,false] (by exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩)
  have h2 := h ![false,true,false] (by exact ⟨⟨1,rfl⟩,⟨2,rfl⟩⟩)
  have h3 := h ![true,false,false] (by exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩)
  have h4 := h ![true,false,true] (by exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩)
  simp [switchMass, Fin.prod_univ_succ] at h1 h2 h3 h4
  funext i
  fin_cases i
  · exact mixed_pair (mul_pos (hp 1).1 (sub_pos.mpr (hp 2).2)) h1 h2
  · change p 1 = z 1
    apply mixed_pair (b := p 0 * (1-p 2)) (d := z 0 * (1-z 2))
      (mul_pos (hp 0).1 (sub_pos.mpr (hp 2).2))
    · convert h1 using 1 <;> ring
    · convert h3 using 1 <;> ring
  · change p 2 = z 2
    apply mixed_pair (b := p 0 * (1-p 1)) (d := z 0 * (1-z 1))
      (mul_pos (hp 0).1 (sub_pos.mpr (hp 1).2))
    · convert h4 using 1 <;> ring
    · convert h3 using 1 <;> ring

/-- Theorem 1. Identification when both models are positive. -/
theorem mixed_switch_masses_identify (p z : Inheritance) (hp : positive p)
    (hz : positive z)
    (h : ∀ s, mixed s → switchMass p s = switchMass z s) :
    p = z := by
  have _ := hz
  exact identify_from_positive p z hp h

/-- Theorem 1. Opposite top orders match exactly under complement and balance. -/
theorem quintet_reversal_balance (p q : Inheritance) (hp : positive p)
    (hq : positive q) :
    quintetAgreesAcrossReversal p q ↔ q = complement p ∧ leftMass p = rightMass p := by
  constructor
  · rintro ⟨hm,ha,_⟩
    have h := mixed_switch_masses_identify p (complement q) hp (positive_complement q hq) hm
    have he : q = complement p := by rw [h, complement_twice]
    rw [he] at ha
    exact ⟨he,ha⟩
  · rintro ⟨rfl,h⟩
    refine ⟨?_,h,?_⟩
    · rw [complement_twice]
      exact fun _ _ => rfl
    · change rightMass p = leftMass (complement (complement p))
      rw [complement_twice]
      exact h.symm

/-- Theorem 2. The off-diagonal products have only the homogeneous
    complement ambiguity, or identify the vector directly. -/
lemma off_diagonal_identification (p z : Inheritance)
    (h : quartetMixedAgrees p z) :
    z = p ∨ ((∀ i j, p i = p j) ∧ z = complement p) := by
  have shift (i j : Fin 3) : z i - p i = z j - p j := by
    by_cases hne : i = j
    · exact congrArg (fun k => z k - p k) hne
    · linarith [h i j hne, h j i (Ne.symm hne)]
  by_cases he : z 0 = p 0
  · left
    funext i
    linarith [shift i 0]
  have opp (i j : Fin 3) (hij : i ≠ j) : z i = 1 - p j := by
    have ht : z i - p i ≠ 0 := by rw [shift i 0]; exact sub_ne_zero.mpr he
    have hmul : (z i - p i) * (z i + p j - 1) = 0 := by
      linear_combination h i j hij + z i * (shift i j)
    linarith [(mul_eq_zero.mp hmul).resolve_left ht]
  have heq (i j : Fin 3) : p i = p j := by
    obtain ⟨k,hi,hj⟩ := (show ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
    linarith [opp k i hi, opp k j hj]
  right
  refine ⟨heq, ?_⟩
  funext i
  unfold complement
  obtain ⟨j,hj⟩ := (show ∀ i : Fin 3, ∃ j, i ≠ j by decide) i
  rw [opp i j hj, heq j i]

/-- Theorem 2. Identification on the open parameter cube. -/
theorem quartet_mixed_identification (p z : Inheritance) (hp : positive p)
    (hz : positive z) (h : quartetMixedAgrees p z) :
    z = p ∨ ((∀ i j, p i = p j) ∧ z = complement p) := by
  have _ := hp
  have _ := hz
  exact off_diagonal_identification p z h

/-- Theorem 3. Mass of the two positive, orientation-specific extremes. -/
theorem sextet_directional_mass_positive (p : Inheritance) (hp : positive p) :
    0 < leftMass p + rightMass p := by
  exact add_pos (Finset.prod_pos fun i _ => (hp i).1)
    (Finset.prod_pos fun i _ => sub_pos.mpr (hp i).2)

/-- Corollary 4. Error at most epsilon for each event retains a witness gap
    of at least w minus twice epsilon. -/
theorem perturbed_witness_gap (w favored opposite epsilon : ℝ)
    (hf : w - epsilon ≤ favored) (ho : opposite ≤ epsilon) :
    w - 2 * epsilon ≤ favored - opposite := by
  linarith

/-- Section 4. Metric distances with a common pendant offset separate the
    two orders by twice the positive top-side separation. -/
theorem metric_witness_sign (pendant d : ℝ) (hd : 0 < d) :
    (pendant - d) - (pendant + d) < 0 ∧
    0 < (pendant + d) - (pendant - d) := by
  constructor <;> linarith

end TypeFourteenProof
