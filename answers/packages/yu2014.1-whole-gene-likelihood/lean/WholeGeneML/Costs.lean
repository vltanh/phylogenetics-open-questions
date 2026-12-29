module

public import WholeGeneML.DatedFit

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {I P A : Type} {S : I → Type}
variable [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]

omit [IsOrderedAddMonoid A] in
lemma cost_bound (a : Term S P → A) (L : List (Term S P)) :
    0 ≤ cost a L ∧ ∀ b ∈ L, a b ≤ cost a L := by
  induction L with
  | nil => simp [cost]
  | cons b L ih =>
    change _ ≤ max (a b) (cost a L) ∧ ∀ c ∈ _, a c ≤ max (a b) (cost a L)
    refine ⟨ih.1.trans (le_max_right _ _),fun c e => ?_⟩
    rcases List.mem_cons.mp e with rfl | h
    · exact le_max_left _ _
    · exact (ih.2 c h).trans (le_max_right _ _)

omit [IsOrderedAddMonoid A] in
lemma cost_le (a : Term S P → A) (L : List (Term S P)) (u : A) (p : 0 ≤ u)
    (h : ∀ b ∈ L, a b ≤ u) : cost a L ≤ u := by
  induction L with
  | nil => exact p
  | cons b L ih =>
    exact max_le (h b (by simp)) (ih fun c g => h c (by simp [g]))

lemma joined_cost (a : Term S P → A)
    (z : a ⟨fun _ _ => 0,.num 1⟩ = 0)
    (h : ∀ b c, a (b.mul c) = a b + a c) (d : Data S P) :
    cost a (joined d) ≤ estimate a d := by
  induction d with
  | nil => simp [cost,joined,estimate,z]
  | cons l d ih =>
    rw [joined]
    change _ ≤ cost a (entries l) + estimate a d
    apply cost_le
    · exact add_nonneg (cost_bound _ _).1 ((cost_bound _ _).1.trans ih)
    intro b g
    obtain ⟨u,e,f⟩ := List.mem_flatMap.mp g
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp f
    rw [h]
    exact add_le_add ((cost_bound _ _).2 u e) (((cost_bound _ _).2 v k).trans ih)

/-- `lem:datedcost` The dated loss allowances are bounded by sums of within-locus maxima. -/
theorem Proof.dated_cost {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (d : Data S P) (t : Slots S ℝ) :
    limitDepth (joined d) ≤ estimate (fun b => b.routing.depth) d ∧
    limitTime (joined d) t ≤ estimate (fun b => exposure b.charge t) d := by
  refine ⟨joined_cost (fun b => b.routing.depth) rfl (fun _ _ => rfl) d,
    joined_cost (fun b => exposure b.charge t) ?_ (fun _ _ => ?_) d⟩
  · simp [exposure]
  · simp [exposure,Term.mul,add_mul,sum_add_distrib]

/-- `cor:implementation` A dated fit with a multiplicative guarantee can use only per-locus cost calculations. -/
theorem Proof.local_fit {I P : Type} {S : I → Type} [Fintype P] [Fintype I]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (d : Data S P) (c : I → ℝ) (p : ∀ i, 0 < c i)
    (t : Slots S ℝ) (b : divides c t) (a : ∀ i j, 0 < t i j)
    (δ : ℝ) (h : δ ∈ Set.Ioc (0:ℝ) 1) (k : ℕ) :
    ∃ (q : ∀ i, S i) (j : P → Fin (k+1)),
      let u := perturbed (corner c q) t δ
      divides c u ∧ (∀ i r, 0 < u i r) ∧ interior (point k j) ∧
        ∀ x s, cube x → divides c s →
          Real.exp (-δ * estimate (fun f => exposure f.charge t) d) *
            fraction k ^ estimate (fun f => f.routing.depth) d * dated d x s ≤
              dated d (point k j) u := by
  obtain ⟨q,j,b',g,m,l⟩ := Proof.dated_fit d c p t b a δ h k
  refine ⟨q,j,b',g,m,fun x s e o => le_trans ?_ (l x s e o)⟩
  obtain ⟨r,v⟩ := Proof.dated_cost d t
  obtain ⟨u,w⟩ := rho_range k
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left v (neg_nonpos.mpr h.1.le)))
      (pow_le_pow_of_le_one u.le w r) (pow_nonneg u.le _) (Real.exp_pos _).le
  rw [Proof.dated_value,total]
  apply List.sum_nonneg
  intro f t'
  obtain ⟨g',_,rfl⟩ := List.mem_map.mp t'
  exact mul_nonneg (Real.exp_pos _).le (nonneg _ _ e)

end
end WholeGeneML
