module

public import CoupledQuartets.JointModel
public import CoupledQuartets.Profile
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {q : ℕ} {G : Type} [Fintype G]

lemma select_mass (d : G → ℕ) (n : ℕ) (h : n ≤ ∑ g, d g) :
    ∃ c : G → ℕ, (∀ g, c g ≤ d g) ∧ ∑ g, c g = n := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    have lt : ∑ g, c g < ∑ g, d g := by omega
    obtain ⟨x,_,hx⟩ := Finset.exists_lt_of_sum_lt lt
    refine ⟨fun g => c g + if g = x then 1 else 0,?_,?_⟩
    · intro g
      by_cases e : g = x
      · simpa [e] using hx
      · simp [e,hc g]
    · simp [Finset.sum_add_distrib,he]

lemma joint_cf (readout : G → Fin q → Resolution) (p : CFTable q)
    (h : jointLaw readout p) : isCF p := by
  obtain ⟨w,hw,he,hr⟩ := h
  constructor
  · intro k i
    rw [hr]
    exact Finset.sum_nonneg fun g _ => hw g
  · intro k
    simp_rw [hr]
    rw [Finset.sum_fiberwise,he]

lemma table_total (readout : G → Fin q → Resolution) (d : G → ℕ) :
    rowTotal (tableOf readout d) (∑ g, d g) :=
  fun k => Finset.sum_fiberwise Finset.univ (fun g => readout g k) d

theorem joint_rounding {q : ℕ} {G : Type} [Fintype G]
    (readout : G → Fin q → Resolution) (p : CFTable q)
    (h : jointLaw readout p) (n : ℕ) :
    ∃ d : G → ℕ, ∑ g, d g = n ∧
      capacity p (tableOf readout d) ((n:ℝ)+Fintype.card G) := by
  obtain ⟨w,hw,he,hr⟩ := h
  let a := (n:ℝ) + Fintype.card G
  let b (g : G) := ⌊a * w g⌋₊
  have cap : n ≤ ∑ g, b g := by
    have le : ∑ g, a * w g ≤ ∑ g, ((b g:ℝ) + 1) :=
      Finset.sum_le_sum fun g _ => (Nat.lt_floor_add_one _).le
    rw [← Finset.mul_sum,he,mul_one,Finset.sum_add_distrib,← Nat.cast_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at le
    exact Nat.cast_le.mp (le_of_add_le_add_right le : (n:ℝ) ≤ ↑(∑ g, b g))
  obtain ⟨d,hd,eq⟩ := select_mass b n cap
  refine ⟨d,eq,?_⟩
  intro k i
  rw [hr,Finset.mul_sum,tableOf,Nat.cast_sum]
  exact Finset.sum_le_sum fun g _ =>
    (Nat.cast_le.mpr (hd g)).trans (Nat.floor_le (mul_nonneg (by positivity) (hw g)))

theorem joint_inclusion {q : ℕ} {G : Type} [Fintype G]
    (readout : G → Fin q → Resolution) (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, jointLaw readout p) (hcj : ∀ p ∈ J, isCF p) :
    I ⊆ J ↔ ∀ d : G → ℕ, 0 < ∑ g, d g →
      profile I (tableOf readout d) ≤ profile J (tableOf readout d) := by
  have good := fun p hp => joint_cf readout p (hci p hp)
  constructor
  · intro h d hd
    exact (profile_inclusion I J hi hj hni hnj good hcj).mp h _
      ⟨_,hd,table_total readout d⟩
  · intro h p hp
    by_contra outside
    obtain ⟨δ,hδ,away⟩ := exclusion_margin p J (good p hp) hj hnj hcj outside
    obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card G:ℝ) / δ)
    have hn0 : 0 < n := Nat.cast_pos.mp
      ((by positivity : (0:ℝ) ≤ Fintype.card G / δ).trans_lt hn)
    obtain ⟨d,he,hc⟩ := joint_rounding readout p (hci p hp) n
    have bd : (n:ℝ) + Fintype.card G ≤ (1+δ) * n := by linarith [(div_lt_iff₀ hδ).mp hn]
    have ht := table_total readout d
    rw [he] at ht
    have gap := away n hn0 _ ht (fun k i =>
      (hc k i).trans (mul_le_mul_of_nonneg_right bd ((good p hp).1 k i)))
    obtain ⟨_,_,eq,hbest⟩ := profile_attained I hi hni (tableOf readout d)
    exact gap.not_ge ((hbest p hp).trans (eq.le.trans (h d (by omega))))

theorem joint_equivalence {q : ℕ} {G : Type} [Fintype G]
    (readout : G → Fin q → Resolution) (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, jointLaw readout p) (hcj : ∀ p ∈ J, jointLaw readout p) :
    I = J ↔ ∀ d : G → ℕ, 0 < ∑ g, d g →
      profile I (tableOf readout d) = profile J (tableOf readout d) := by
  constructor
  · rintro rfl _ _
    rfl
  · intro h
    exact Set.Subset.antisymm
      ((joint_inclusion readout I J hi hj hni hnj hci
        (fun p hp => joint_cf readout p (hcj p hp))).mpr fun d hd => (h d hd).le)
      ((joint_inclusion readout J I hj hi hnj hni hcj
        (fun p hp => joint_cf readout p (hci p hp))).mpr fun d hd => (h d hd).ge)

end CoupledQuartets
