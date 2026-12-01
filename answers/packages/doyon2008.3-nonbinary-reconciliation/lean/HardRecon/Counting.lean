import HardRecon.Model

namespace HardRecon.Tree

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {C R : Type*} [Fintype C] [CommSemiring R]

theorem partition_by_root {A : Type*} [Fintype A]
    (root : A → C) (w : A → R) (f : C → R) :
    (∑ c, f c * ∑ a, if root a = c then w a else 0) =
      ∑ a, f (root a) * w a := by
  classical
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

noncomputable def localSum (allow : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) : R := by
  classical
  exact ∑ a : Assignment C t,
    if root t a = c then (if Local allow rel t a then weight v e t a else 0) else 0

theorem sum_assignment_node {n : ℕ} (f : Fin (n + 2) → Tree)
    (w : Assignment C (.node n f) → R) :
    (∑ a, w a) = ∑ c : C, ∑ a : (i : Fin (n + 2)) → Assignment C (f i), w (c, a) := by
  classical
  exact Fintype.sum_prod_type w

/-- Canonical child-product decomposition. Every complete assignment has a
unique production and a unique child assignment in each indexed subtree. -/
theorem child_decomposition (allow : Tree → C → Prop) (rel : C → C → Prop)
    {n : ℕ} (f : Fin (n + 2) → Tree) (c : C) (hc : allow (.node n f) c) :
    Nonempty (
      {a : Assignment C (.node n f) // Local allow rel (.node n f) a ∧ root (.node n f) a = c}
      ≃ ((i : Fin (n + 2)) →
          {a : Assignment C (f i) // rel c (root (f i) a) ∧ Local allow rel (f i) a})) := by
  classical
  refine ⟨{
    toFun := fun a i => ⟨a.val.2 i, ?_⟩
    invFun := fun a => ⟨(c, fun i => (a i).val), ⟨hc, fun i => (a i).property⟩, rfl⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · have hroot : a.val.1 = c := a.property.2
    simpa only [hroot] using a.property.1.2 i
  · intro a
    apply Subtype.ext
    apply Prod.ext
    · exact a.property.2.symm
    · rfl
  · intro a
    funext i
    apply Subtype.ext
    rfl

theorem extension_sum (allow : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) :
    (∑ d, if rel c d then e c d * localSum allow rel v e t d else 0) =
      ∑ a : Assignment C t,
        if Local allow rel t a ∧ rel c (root t a)
        then e c (root t a) * weight v e t a else 0 := by
  classical
  have h := partition_by_root (root t)
    (fun a => if Local allow rel t a then weight v e t a else 0)
    (fun d => if rel c d then e c d else 0)
  simpa only [localSum, ite_mul, zero_mul, mul_ite, mul_zero,
    ← ite_and, and_comm] using h

/-- Unrestricted arity is handled by a dependent product of actual child
assignments. The product is not over unlabeled tree shapes or resolutions. -/
theorem dp_eq_localSum (allow : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) :
    ∀ c, dp allow rel v e t c = localSum allow rel v e t c := by
  classical
  induction t with
  | leaf x =>
      intro c
      change (if allow (.leaf x) c then v (.leaf x) c else 0) =
        ∑ a : C, if a = c then (if allow (.leaf x) a then v (.leaf x) a else 0) else 0
      simp
  | node n f ih =>
      intro c
      rw [dp.eq_2]
      simp_rw [ih, extension_sum]
      unfold localSum
      rw [sum_assignment_node]
      simp only [root.eq_2, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Local.eq_2, weight.eq_2]
      by_cases h : allow (.node n f) c
      · simp only [h, ite_true, true_and]
        rw [Fintype.prod_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Fintype.prod_ite_zero]
        have he : (∀ i, Local allow rel (f i) (a i) ∧ rel c (root (f i) (a i))) ↔
            (∀ i, rel c (root (f i) (a i)) ∧ Local allow rel (f i) (a i)) := by
          simp only [and_comm]
        simp only [he, mul_ite, mul_zero]
      · simp [h]

/-- Exact weighted counting against the full-ancestor specification. -/
theorem dp_eq_specification (allow : Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) :
    dp allow rel v e t c = specification allow rel v e t c := by
  classical
  rw [dp_eq_localSum]
  unfold localSum specification
  apply Finset.sum_congr rfl
  intro a ha
  rw [global_iff_local (allow := allow) (rel := rel) htrans]
  by_cases h1 : root t a = c <;> by_cases h2 : Local allow rel t a
  <;> simp [h1, h2]

theorem monomial_mul (d l e k : ℕ) :
    monomial d l * monomial e k = monomial (d + e) (l + k) := by
  simp [monomial, Polynomial.monomial_mul_monomial]

theorem monomial_prod {I : Type*} [Fintype I] (d l : I → ℕ) :
    (∏ i, monomial (d i) (l i)) = monomial (∑ i, d i) (∑ i, l i) := by
  classical
  have aux : ∀ u : Finset I, (∏ i ∈ u, monomial (d i) (l i)) =
      monomial (∑ i ∈ u, d i) (∑ i ∈ u, l i) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp [monomial]
    | @insert i u hi ih =>
        rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, Finset.sum_insert hi,
          monomial_mul]
  exact aux Finset.univ

theorem monomial_weight {C : Type*}
    (dv lv : Tree → C → ℕ) (de le : C → C → ℕ)
    (t : Tree) (a : Assignment C t) :
    weight (fun g c => monomial (dv g c) (lv g c))
      (fun c d => monomial (de c d) (le c d)) t a =
    monomial (cost dv de t a) (cost lv le t a) := by
  induction t with
  | leaf x => rfl
  | node n f ih =>
      simp only [weight.eq_2, cost.eq_2]
      simp_rw [ih, monomial_mul]
      rw [monomial_prod, monomial_mul]

/-- Both coefficient indices refer to the actual concrete event/loss counts. -/
theorem joint_coefficient (s : SpeciesTree) (stem : Bool)
    (t : Tree) (c : s.State stem) (d l : ℕ) :
    ((jointProfile s stem t c).coeff d).coeff l = numberAtCost s stem t c d l := by
  classical
  unfold jointProfile
  rw [dp_eq_specification (allowed s) (fun a b : s.State stem => compatible a.val b.val)
    (fun h1 h2 => compatible_trans h1 h2)]
  unfold specification numberAtCost
  simp_rw [monomial_weight]
  simp only [Polynomial.finsetSum_coeff, apply_ite, Polynomial.coeff_zero,
    monomial, Polynomial.coeff_monomial]
  simp only [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hg : Global (allowed s) (fun c d => compatible c.val d.val) t a
  <;> by_cases hr : root t a = c
  <;> by_cases hd : cost vertexDup (fun _ _ => 0) t a = d
  <;> by_cases hl : cost (vertexLoss s) (fun c d => s.edgeLoss c.val d.val) t a = l
  <;> simp_all [eq_comm]

end HardRecon.Tree
