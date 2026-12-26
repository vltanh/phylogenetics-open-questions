import TropicalKernels.Geometry

-- The finite certificates expand all pairs and all coordinate inequalities.
set_option maxHeartbeats 0

namespace TropicalKernels
open scoped BigOperators
noncomputable section

theorem witness_certificate (i j : Fin 8) :
    SpanCertificate (witness i) (witness j) (witnessDistance i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [SpanCertificate, witness, witnessDistance,
      Fin.forall_fin_succ, Fin.exists_fin_succ]

theorem witness_distance (i j : Fin 8) :
    tropicalDist (witness i) (witness j) = witnessDistance i j :=
  tropicalDist_eq_of_certificate _ _ _ (witness_certificate i j)

theorem witness_weight_zero : (∑ i : Fin 8, witnessWeight i) = 0 := by
  norm_num [witnessWeight, Fin.sum_univ_succ]

theorem witness_negative_type_quadratic : qform witnessDistance witnessWeight = 4 := by
  norm_num [qform, witnessDistance, witnessWeight, Fin.sum_univ_succ]

theorem witness_laws_probability :
    (∀ i, 0 ≤ positiveLaw i) ∧ (∑ i, positiveLaw i) = 1 ∧
    (∀ i, 0 ≤ negativeLaw i) ∧ (∑ i, negativeLaw i) = 1 := by
  norm_num [positiveLaw, negativeLaw, Fin.forall_fin_succ, Fin.sum_univ_succ]

theorem witness_negative_energy : energy witnessDistance positiveLaw negativeLaw = -4 / 625 := by
  norm_num [energy, positiveLaw, negativeLaw, witnessDistance, Fin.sum_univ_succ]

theorem witness_not_CND : ¬ CND (fun i j => tropicalDist (witness i) (witness j)) := by
  intro h
  have hh := h witnessWeight witness_weight_zero
  simp_rw [witness_distance] at hh
  rw [witness_negative_type_quadratic] at hh
  norm_num at hh

theorem witness_kernel_polynomial (q : ℝ) :
    qform (fun i j => q ^ witnessExponent i j) witnessWeight =
      2 * (q - 1) * (8 * q ^ 2 + 199 * q - 205) := by
  norm_num [qform, witnessWeight, witnessExponent, Fin.sum_univ_succ]
  ring

theorem witness_kernel_negative (q : ℝ) (hlo : 199 / 200 ≤ q) (hhi : q < 1) :
    qform (fun i j => q ^ witnessExponent i j) witnessWeight < 0 := by
  rw [witness_kernel_polynomial]
  have hp : 0 < 8 * q ^ 2 + 199 * q - 205 := by
    nlinarith [sq_nonneg (q - 199 / 200)]
  have hn : (q - 1) * (8 * q ^ 2 + 199 * q - 205) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hp
  nlinarith

theorem witness_exponent_coe (i j : Fin 8) :
    (witnessExponent i j : ℝ) = witnessDistance i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessExponent, witnessDistance]

theorem witness_laplace_every_bandwidth (lam : ℝ) (hlam : 0 < lam) :
    qform (fun i j => Real.exp (-lam * tropicalDist
      (fun k => (1 / (1000 * lam)) * witness i k + 3 / (1000 * lam))
      (fun k => (1 / (1000 * lam)) * witness j k + 3 / (1000 * lam))))
        witnessWeight < 0 := by
  have hs : 0 ≤ 1 / (1000 * lam) := by positivity
  have hd (i j : Fin 8) : tropicalDist
      (fun k => (1 / (1000 * lam)) * witness i k + 3 / (1000 * lam))
      (fun k => (1 / (1000 * lam)) * witness j k + 3 / (1000 * lam)) =
        (1 / (1000 * lam)) * witnessDistance i j :=
    tropicalDist_eq_of_certificate _ _ _
      (scale_span_certificate _ _ _ _ _ _ (witness_certificate i j) hs)
  have he (i j : Fin 8) :
      Real.exp (-lam * ((1 / (1000 * lam)) * witnessDistance i j)) =
        Real.exp (-1 / 1000) ^ witnessExponent i j := by
    rw [← witness_exponent_coe]
    have ha : -lam * ((1 / (1000 * lam)) * (witnessExponent i j : ℝ)) =
        (-1 / 1000 : ℝ) * (witnessExponent i j : ℝ) := by
      field_simp [ne_of_gt hlam] <;> ring
    rw [ha, Real.exp_mul_natCast]
  have hlo : (199 / 200 : ℝ) ≤ Real.exp (-1 / 1000) := by
    have h := Real.add_one_le_exp (-1 / 1000 : ℝ)
    linarith
  have hhi : Real.exp (-1 / 1000 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simp_rw [hd, he]
  exact witness_kernel_negative _ hlo hhi

theorem binary_certificate (i j : Fin 8) :
    SpanCertificate (binaryWitness i) (binaryWitness j) (binaryDistance i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [SpanCertificate, binaryWitness, binaryDistance,
      Fin.forall_fin_succ, Fin.exists_fin_succ]

theorem binary_distance (i j : Fin 8) :
    tropicalDist (binaryWitness i) (binaryWitness j) = binaryDistance i j :=
  tropicalDist_eq_of_certificate _ _ _ (binary_certificate i j)

theorem binary_negative_type_quadratic :
    qform binaryDistance witnessWeight = 171 / 100 := by
  norm_num [qform, binaryDistance, witnessWeight, Fin.sum_univ_succ]

theorem binary_negative_energy : energy binaryDistance positiveLaw negativeLaw = -171 / 62500 := by
  norm_num [energy, positiveLaw, negativeLaw, binaryDistance, Fin.sum_univ_succ]

theorem edge4Index_surjective : Function.Surjective edge4Index := by
  intro k
  fin_cases k
  · exact ⟨⟨(0, 1), by decide⟩, by norm_num [edge4Index]⟩
  · exact ⟨⟨(0, 2), by decide⟩, by norm_num [edge4Index]⟩
  · exact ⟨⟨(0, 3), by decide⟩, by norm_num [edge4Index]⟩
  · exact ⟨⟨(1, 2), by decide⟩, by norm_num [edge4Index]⟩
  · exact ⟨⟨(1, 3), by decide⟩, by norm_num [edge4Index]⟩
  · exact ⟨⟨(2, 3), by decide⟩, by norm_num [edge4Index]⟩

theorem witness_ultrametric (i : Fin 8) :
    Ultrametric ((fun k => witness i k + 3) ∘ edge4Index) ∧
      ∀ e : Edge 4, 0 < witness i (edge4Index e) + 3 := by
  constructor
  · intro a b c hab hbc
    have triples : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
        (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by omega
    rcases triples with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> fin_cases i <;>
      norm_num [Function.comp_def, edge4Index, witness, Fin.lt_def] at *
  · rintro ⟨⟨a, b⟩, hab⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [edge4Index, witness] at *

theorem binary_witness_strict (i : Fin 8) :
    StrictUltrametric (binaryWitness i ∘ edge4Index) := by
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [Function.comp_def, edge4Index, binaryWitness] at *
  · intro a b c hab hbc
    have triples : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
        (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by omega
    rcases triples with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> fin_cases i <;>
      norm_num [Function.comp_def, edge4Index, binaryWitness] at *

theorem binary_witness_upper (i : Fin 8) (k : Fin 6) : binaryWitness i k ≤ 3 := by
  fin_cases i <;> fin_cases k <;> norm_num [binaryWitness]

theorem binary_witness_first (i : Fin 8) : binaryWitness i 0 = 3 := by
  fin_cases i <;> norm_num [binaryWitness]

theorem extensionIndex_surjective (n : ℕ) (hn : 4 ≤ n) :
    Function.Surjective (@extensionIndex n) := by
  intro k
  obtain ⟨⟨⟨a, b⟩, hab⟩, hk⟩ := edge4Index_surjective k
  let a' : Fin n := ⟨a.val, by have := a.isLt; omega⟩
  let b' : Fin n := ⟨b.val, by have := b.isLt; omega⟩
  refine ⟨⟨(a', b'), by exact hab⟩, ?_⟩
  simpa [extensionIndex, a', b', b.isLt] using hk

theorem extended_binary_distance (n : ℕ) (hn : 4 ≤ n) (i j : Fin 8) :
    tropicalDist (@extendedBinary n i) (@extendedBinary n j) = binaryDistance i j := by
  unfold extendedBinary
  rw [tropicalDist_common_offset]
  exact (tropicalDist_reindex extensionIndex (extensionIndex_surjective n hn)
    (binaryWitness i) (binaryWitness j)).trans (binary_distance i j)

theorem extended_binary_new {n : ℕ} (i : Fin 8) (e : Edge n)
    (he : ¬ e.val.2.val < 4) : extendedBinary i e = (e.val.2.val : ℝ) := by
  simp [extendedBinary, extensionIndex, he, binary_witness_first]

theorem extended_binary_strict (n : ℕ) (hn : 4 ≤ n) (i : Fin 8) :
    StrictUltrametric (@extendedBinary n i) := by
  constructor
  · intro e
    by_cases he : e.val.2.val < 4
    · have he1 : e.val.1.val < 4 := by have := e.property; omega
      have hp := (binary_witness_strict i).1
        ⟨(⟨e.val.1.val, he1⟩, ⟨e.val.2.val, he⟩), e.property⟩
      simpa [extendedBinary, extensionIndex, he, Function.comp_def] using hp
    · rw [extended_binary_new i e he]
      exact_mod_cast (show 0 < e.val.2.val by omega)
  · intro a b c hab hbc
    by_cases hc : c.val < 4
    · have hb : b.val < 4 := by have : b.val < c.val := hbc; omega
      have ha : a.val < 4 := by have : a.val < b.val := hab; omega
      have ht := (binary_witness_strict i).2
        ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ hab hbc
      simpa [extendedBinary, extensionIndex, ha, hb, hc, Function.comp_def] using ht
    · left
      have hac : extendedBinary i ⟨(a, c), lt_trans hab hbc⟩ = (c.val : ℝ) :=
        extended_binary_new i _ hc
      have hbc' : extendedBinary i ⟨(b, c), hbc⟩ = (c.val : ℝ) :=
        extended_binary_new i _ hc
      refine ⟨?_, hac.trans hbc'.symm⟩
      rw [hac]
      by_cases hb : b.val < 4
      · have hu := binary_witness_upper i (extensionIndex ⟨(a, b), hab⟩)
        have hc4 : (4 : ℝ) ≤ c.val := by exact_mod_cast (show 4 ≤ c.val by omega)
        simpa only [extendedBinary, hb, if_true, add_zero] using (lt_of_le_of_lt hu (by linarith))
      · rw [extended_binary_new i _ hb]
        exact_mod_cast hbc

theorem all_taxa_binary_not_CND (n : ℕ) (hn : 4 ≤ n) :
    ¬ CND (fun i j => tropicalDist (@extendedBinary n i) (@extendedBinary n j)) := by
  intro h
  have hh := h witnessWeight witness_weight_zero
  simp_rw [extended_binary_distance n hn] at hh
  rw [binary_negative_type_quadratic] at hh
  norm_num at hh

theorem tripod_certificate (i j : Fin 4) :
    SpanCertificate (tripod i) (tripod j) (tripodDistance i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [SpanCertificate, tripod, tripodDistance,
      Fin.forall_fin_succ, Fin.exists_fin_succ]

theorem tripod_square_failure :
    (∑ i : Fin 4, tripodWeight i) = 0 ∧
    qform (fun i j => (tropicalDist (tripod i) (tripod j)) ^ 2) tripodWeight = 6 := by
  have hd : ∀ i j, tropicalDist (tripod i) (tripod j) = tripodDistance i j :=
    fun i j => tropicalDist_eq_of_certificate _ _ _ (tripod_certificate i j)
  simp_rw [hd]
  norm_num [qform, tripodWeight, tripodDistance, Fin.sum_univ_succ]

theorem tripod_positive_ultrametric :
    (∀ i k, 0 < tripod i k + 2) ∧ ∀ i,
      tripod i 0 + 2 ≤ max (tripod i 1 + 2) (tripod i 2 + 2) ∧
      tripod i 1 + 2 ≤ max (tripod i 0 + 2) (tripod i 2 + 2) ∧
      tripod i 2 + 2 ≤ max (tripod i 0 + 2) (tripod i 1 + 2) := by
  norm_num [tripod, Fin.forall_fin_succ]

end
end TropicalKernels
