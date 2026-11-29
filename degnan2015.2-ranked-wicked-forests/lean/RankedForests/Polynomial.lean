import Mathlib

/-! Computable sparse polynomial certificates.
A monomial is a list of variable indices; repetition denotes a power.
This representation does not use the noncomputable operations of MvPolynomial.
The soundness lemma does not require sorted monomials: it groups identical lists.
-/
namespace RankedForests

abbrev Poly := List (List ℕ × ℚ)

def coeff (p : Poly) (m : List ℕ) : ℚ :=
  (p.map fun t => if t.1 = m then t.2 else 0).sum

def support (p : Poly) : Finset (List ℕ) :=
  (p.map Prod.fst).toFinset

noncomputable def monomial (m : List ℕ) (x : ℕ → ℝ) : ℝ :=
  (m.map x).prod

noncomputable def peval (p : Poly) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * monomial t.1 x).sum

def samePoly (p q : Poly) : Prop :=
  ∀ m ∈ support p ∪ support q, coeff p m = coeff q m

instance (p q : Poly) : Decidable (samePoly p q) := by
  unfold samePoly
  infer_instance

private theorem term_mem_support {p : Poly} {t : List ℕ × ℚ}
    (ht : t ∈ p) : t.1 ∈ support p := by
  simp only [support, List.mem_toFinset, List.mem_map]
  exact ⟨t, ht, rfl⟩

/-- Regroup any sparse expression by coefficients over a finite containing set. -/
theorem peval_group (p : Poly) (s : Finset (List ℕ)) (x : ℕ → ℝ)
    (hs : ∀ t ∈ p, t.1 ∈ s) :
    peval p x = s.sum (fun m => (coeff p m : ℝ) * monomial m x) := by
  revert hs
  induction p with
  | nil => intro hs; simp [peval, coeff]
  | cons a p ih =>
      intro hs
      have ha : a.1 ∈ s := hs a (by simp)
      have hp : ∀ t ∈ p, t.1 ∈ s := by
        intro t ht
        exact hs t (by simp [ht])
      have ih' := ih hp
      have hsingle :
          s.sum (fun m => ((if a.1 = m then a.2 else 0 : ℚ) : ℝ) *
            monomial m x) = (a.2 : ℝ) * monomial a.1 x := by
        simp [ite_mul, ha, eq_comm]
      calc
        peval (a :: p) x = (a.2 : ℝ) * monomial a.1 x + peval p x := by
          rfl
        _ = s.sum (fun m => ((if a.1 = m then a.2 else 0 : ℚ) : ℝ) *
              monomial m x) +
            s.sum (fun m => (coeff p m : ℝ) * monomial m x) := by
          rw [hsingle, ← ih']
        _ = s.sum (fun m => (coeff (a :: p) m : ℝ) * monomial m x) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro m hm
          simp only [coeff, List.map_cons, List.sum_cons, Rat.cast_add, add_mul]

/-- Coefficient equality on the finite union of supports implies equality at
all real inputs. Only the coefficient comparison is evaluated by `decide`. -/
theorem samePoly_sound {p q : Poly} (h : samePoly p q) (x : ℕ → ℝ) :
    peval p x = peval q x := by
  let s := support p ∪ support q
  have hp : ∀ t ∈ p, t.1 ∈ s := by
    intro t ht
    exact Finset.mem_union_left _ (term_mem_support ht)
  have hq : ∀ t ∈ q, t.1 ∈ s := by
    intro t ht
    exact Finset.mem_union_right _ (term_mem_support ht)
  rw [peval_group p s x hp, peval_group q s x hq]
  apply Finset.sum_congr rfl
  intro m hm
  exact congrArg (fun c : ℚ => (c : ℝ) * monomial m x) (h m hm)

end RankedForests
