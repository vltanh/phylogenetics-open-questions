module
public import AlignmentMargins.Product

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

noncomputable def edgeParameter {n : ℕ} (M : Model n) (v : Fin M.k) : ℝ :=
  if v = M.root then 0 else M.theta v

noncomputable def stepLaw {n q : ℕ} [NeZero q] (M : Model n) (v : Fin M.k)
    (a : Fin q) : ℝ := equalInput (edgeParameter M v) 0 a

def innovation {n q : ℕ} [NeZero q] (M : Model n) (z : Fin M.k → Fin q) (v : Fin M.k) :
    Fin q := match M.parent v with
  | none => z v
  | some p => z v - z p

lemma ancestry_le {n : ℕ} (M : Model n) {u v : Fin M.k}
    (h : Relation.ReflTransGen (fun x y => M.parent y = some x) u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hr ih => exact ih.trans (M.ordered _ _ hr).le

open scoped Classical

lemma ancestry_sum {n q : ℕ} [NeZero q] (M : Model n) (z : Fin M.k → Fin q)
    (v : Fin M.k) :
    (∑ u, if Relation.ReflTransGen (fun x y => M.parent y = some x) u v then
      innovation M z u else 0) = z v := by
  classical
  induction v using WellFoundedLT.induction with
  | ind v ih =>
  cases h : M.parent v with
  | none =>
    rw [sum_eq_single v]
    · simp [innovation,h,Relation.ReflTransGen.refl]
    · intro u _ hu
      apply ite_eq_right
      intro huv
      rcases huv.cases_tail with h'|⟨p,_,hp⟩
      · exact hu h'.symm
      · simp [h] at hp
    · simp
  | some p =>
    let R := fun x y => M.parent y = some x
    have lt := M.ordered _ _ h
    have split (u : Fin M.k) :
        (if Relation.ReflTransGen R u v then innovation M z u else 0) =
         (if u = v then innovation M z u else 0) +
         (if Relation.ReflTransGen R u p then innovation M z u else 0) := by
      by_cases hu : u = v
      · subst u
        have hn : ¬ Relation.ReflTransGen R v p := fun hp => not_lt.mpr (ancestry_le M hp) lt
        simp [hn,Relation.ReflTransGen.refl]
      have eq : Relation.ReflTransGen R u v ↔ Relation.ReflTransGen R u p := by
        refine ⟨fun hv => ?_, fun hv => hv.tail h⟩
        rcases hv.cases_tail with h' | ⟨x,hx,hxy⟩
        · exact False.elim (hu h'.symm)
        dsimp [R] at hxy
        obtain rfl := Option.some.inj (hxy.symm.trans h)
        exact hx
      simp [hu,eq]
    change (∑ u, if Relation.ReflTransGen R u v then innovation M z u else 0) = z v
    simp_rw [split]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),ih p lt]
    simp [innovation,h]

lemma innov_bij {n q : ℕ} [NeZero q] (M : Model n) :
    Function.Bijective (innovation (q := q) M) := by
  have inj : Function.Injective (innovation (q := q) M) := by
    intro x y h
    ext v
    rw [← ancestry_sum M x v,← ancestry_sum M y v,h]
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

lemma stepLaw_sum {n q : ℕ} [NeZero q] (M : Model n) (v : Fin M.k) :
    ∑ a : Fin q, stepLaw M v a = 1 := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp [stepLaw,equalInput,sum_add_distrib]
  field_simp
  ring

lemma stepLaw_weight {n q : ℕ} [NeZero q] (M : Model n) (z : Fin M.k → Fin q) :
    (∏ v, stepLaw M v (innovation M z v)) =
    (1 / (q : ℝ)) * ∏ v : Fin M.k,
      match M.parent v with
      | none => (1:ℝ)
      | some p => equalInput (M.theta v) (z p) (z v) := by
  rw [← Fintype.prod_ite_eq M.root (fun _ => 1/(q:ℝ)),← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  unfold stepLaw edgeParameter innovation equalInput
  cases h : M.parent v with
  | none =>
    obtain rfl := (M.uniqueRoot _).mp h
    simp
  | some p =>
    have hv : v ≠ M.root := fun h' => by simp [(M.uniqueRoot _).mpr h'] at h
    simp [hv,hv.symm,eq_comm (a := (0:Fin q)),sub_eq_zero,eq_comm (a := z p)]

lemma model_expectation {n q : ℕ} [NeZero q] (M : Model n)
    (F : (Fin n → Fin q) → ℝ) :
    ∑ x, siteMass M x * F x =
    ∑ z : Fin M.k → Fin q, (∏ v, stepLaw M v (innovation M z v)) * F (fun i => z (M.tip i)) := by
  classical
  unfold siteMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (fun i => z (M.tip i))]
  · rw [ite_eq_left (fun _ => rfl),stepLaw_weight]
    rfl
  · intro y _ hy
    rw [ite_eq_right (fun h => hy (funext (fun i => (h i).symm))),zero_mul]
  · simp

/-- `thm:failure` The finite equal-input pattern law has total mass one. -/
lemma model_mass {n q : ℕ} (hq : 2 ≤ q) (M : Model n) :
    ∑ x : Fin n → Fin q, siteMass M x = 1 := by
  have : NeZero q := ⟨by omega⟩
  have h := model_expectation M (fun _ : Fin n → Fin q => (1:ℝ))
  simp only [mul_one] at h
  rw [h]
  exact (Fintype.sum_equiv (Equiv.ofBijective (innovation M) (innov_bij M)) _ _
    (fun _ => rfl)).trans (prod_mass (stepLaw (q := q) M) (stepLaw_sum M))

end AlignmentMarginsProof
