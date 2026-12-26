import YoungMixtures.JohnsonSpan

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

/-- The orbit of the three edges of a triangle, not the three-edge claw. -/
def triangle {K : Type} [Zero K] [One K] (q : ℕ) : Tensor (JState q) (Fin 3) K :=
  fun x => if orbitIndex q x = 6 then 1 else 0

theorem triangle_invariant {K : Type} [Zero K] [One K] (q : ℕ) :
    TensorInvariant group (triangle (K := K) q) := by
  rintro g ⟨σ,rfl⟩ x
  simp [triangle,orbitIndex_statePerm]

theorem triangle_relation {K : Type} [Field K] [CharZero K] (q : ℕ) :
    relation (K := K) q (triangle q) = -1 := by
  norm_num [relation,triangle,orbitIndex_representative,weights,Fin.sum_univ_succ]

theorem triangle_not_mem {K : Type} [Field K] [CharZero K] (q : ℕ) :
    triangle (K := K) q ∉ mixtureSpan group := by
  intro h
  have hh := relation_eq_zero q (triangle q) h
  rw [triangle_relation] at hh
  exact (neg_ne_zero.mpr one_ne_zero) hh

/-- The equality asked about in the source fails on this whole family of actions. -/
theorem johnson_mixture_ne_fixed {K : Type} [Field K] [CharZero K] (q : ℕ) :
    mixtureSpan (I := Fin 3) (K := K) (group (α := Ground q)) ≠ fixedSpace group := by
  intro h
  apply triangle_not_mem q
  rw [h]
  exact triangle_invariant q

def witnessBase (q : ℕ) : Tensor (JState q) (Fin 3) ℝ :=
  fun x => 1 + triangle q x

theorem witnessBase_positive (q : ℕ) (x : Fin 3 → JState q) :
    0 < witnessBase q x := by
  simp only [witnessBase,triangle]
  split_ifs <;> norm_num

theorem witnessBase_invariant (q : ℕ) : TensorInvariant group (witnessBase q) := by
  intro g hg x
  simp only [witnessBase,triangle_invariant q g hg x]

theorem witnessBase_mass_positive (q : ℕ) : 0 < mass (witnessBase q) :=
  Finset.sum_pos (fun x hx => witnessBase_positive q x) Finset.univ_nonempty

theorem witnessBase_relation (q : ℕ) : relation q (witnessBase q) = -1 := by
  have hconst : relation (K := ℝ) q (fun _ => 1) = 0 := by
    simpa [relation] using (weights_total (K := ℝ))
  change relation q ((fun _ => 1) + triangle q) = -1
  rw [map_add,hconst,triangle_relation,zero_add]

/-- A strictly positive invariant probability tensor outside every signed tree mixture. -/
def interiorWitness (q : ℕ) : Tensor (JState q) (Fin 3) ℝ :=
  (mass (witnessBase q))⁻¹ • witnessBase q

theorem interiorWitness_positive (q : ℕ) (x : Fin 3 → JState q) :
    0 < interiorWitness q x :=
  mul_pos (inv_pos.mpr (witnessBase_mass_positive q)) (witnessBase_positive q x)

theorem interiorWitness_mass (q : ℕ) : mass (interiorWitness q) = 1 := by
  rw [interiorWitness,map_smul,smul_eq_mul,
    inv_mul_cancel₀ (ne_of_gt (witnessBase_mass_positive q))]

theorem interiorWitness_invariant (q : ℕ) : TensorInvariant group (interiorWitness q) := by
  intro g hg x
  change (mass (witnessBase q))⁻¹ * witnessBase q (g ∘ x) =
    (mass (witnessBase q))⁻¹ * witnessBase q x
  rw [witnessBase_invariant q g hg x]

theorem interiorWitness_not_mem (q : ℕ) : interiorWitness q ∉ mixtureSpan group := by
  intro h
  have hh := relation_eq_zero q (interiorWitness q) h
  rw [interiorWitness,map_smul,witnessBase_relation,smul_eq_mul,mul_neg_one] at hh
  exact (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt (witnessBase_mass_positive q)))) hh

/-- The obstruction occurs in the relative interior of the full invariant simplex. -/
theorem positive_probability_counterexample (q : ℕ) :
    ∃ f : Tensor (JState q) (Fin 3) ℝ,
      TensorInvariant group f ∧ (∀ x, 0 < f x) ∧ mass f = 1 ∧
        f ∉ mixtureSpan group :=
  ⟨interiorWitness q,interiorWitness_invariant q,interiorWitness_positive q,
    interiorWitness_mass q,interiorWitness_not_mem q⟩

end YoungMixtures.Johnson
