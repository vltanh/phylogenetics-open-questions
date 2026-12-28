module

public import CoverTransfer.Uncut

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem edgeWitness {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (e : E) (i : Bool)
    (paidZero : routeFee P (.inl e) i = 0)
    (stable : ∀ b, transitions order P ((e,b),false) = 0) :
    firstBit order P ((e,P.pick (.inl e) i),false) = i := by
  rw [routeFee, ← fixedWord own order listed P (.inl e) trivial _ i
    (stable (P.pick (.inl e) i))] at paidZero
  simp only [move,Nat.add_eq_zero_iff,ite_eq_left_iff,one_ne_zero,imp_false,not_not] at paidZero
  exact paidZero.1.trans paidZero.2

theorem clauseDecoding {V E : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (P : Pass E) :
    violations own want (decode own order P) ≤ clausePass own want order P := by
  let cost (i : Inc E) := transitions order P (i,false) + transitions order P (i,true) +
    checkFee own P i
  have edges (e : E) :
      clauseMiss own want (decode own order P) e ≤
      routeFee P (.inl e) (want e) + (cost (e,true) + cost (e,false)) := by
    unfold clauseMiss
    split
    · exact Nat.zero_le _
    rename_i h
    by_contra! bad
    have z (b : Bool) : cost (e,b) = 0 := by cases b <;> omega
    have st (b : Bool) := paidMismatch own order listed P (e,b) (z b)
    have w := edgeWitness own order listed P e (want e) (by omega) (fun b => (st b).1)
    apply h
    rw [← (st false).2,← (st true).2]
    cases q : P.pick (.inl e) (want e) <;> rw [q] at w
    · exact Or.inl w
    exact Or.inr w
  apply (sum_le_sum fun e _ => edges e).trans
  have a : (∑ e, (cost (e,true) + cost (e,false))) = ∑ i, cost i := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  have b : (∑ w, transitions order P w) =
      ∑ i, (transitions order P (i,false) + transitions order P (i,true)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,add_comm]
  rw [sum_add_distrib,a,clausePass,b,clauseRoutes]
  unfold cost
  simp only [sum_add_distrib]
  omega

theorem staticClauseRoutes {V E : Type} [Fintype E] (own : Inc E → V)
    (want : E → Bool) (c : V → Bool) :
    clauseRoutes own want (staticPass own c) = violations own want c := by
  have ch (i : Inc E) : checkFee own (staticPass own c) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · rename_i eq
      rw [chargeStatic]
      simp [staticBit,terminal,eq]
    rfl
  simp only [clauseRoutes,ch,sum_const_zero,add_zero,violations]
  apply sum_congr rfl
  intro e _
  by_cases h : c (own (e,false)) = want e
  · simp [routeFee,staticPass,terminal,clauseMiss,staticBit,h,move]
  simp [routeFee,staticPass,terminal,clauseMiss,staticBit,Bool.eq_not_of_ne h,move]

theorem clauseUpper {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (B : Scaffold R E) (c : V → Bool) (t : ℕ) :
    clauseScore own want order B (fun _ => false) (staticGuard own c) (staticGuard own c)
      (List.replicate t (staticPass own c)) = 4 * Fintype.card E + t * violations own want c := by
  have a := staticScore own order B c t
  unfold networkScore at a
  unfold clauseScore
  simp only [List.map_replicate,List.sum_replicate,smul_eq_mul,staticRoutes,staticClauseRoutes] at a ⊢
  omega

theorem clauseLower {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (B : Scaffold R E)
    (lab : R ⊕ Rail E → Bool) (front back : Guard E) (passes : List (Pass E))
    (c : ℕ) (h : ∀ P ∈ passes, c ≤ violations own want (decode own order P)) :
    4 * Fintype.card E + passes.length * c ≤
      clauseScore own want order B lab front back passes := by
  have g := guardAccount own order B lab front back passes
  have w : passes.length * c ≤ (passes.map (clausePass own want order)).sum := by
    induction passes with
    | nil => simp
    | cons P ps ih =>
      have a := (h P (by simp)).trans (clauseDecoding own want order listed P)
      have b := ih (fun Q hq => h Q (by simp [hq])) (guardAccount own order B lab front back ps)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
      omega
  unfold networkScore passCost at g
  unfold clausePass at w
  rw [List.sum_map_add] at g w
  unfold clauseScore
  omega

theorem clauseIdentity {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (B : Scaffold R E)
    (c : V → Bool) (least : ∀ x, violations own want c ≤ violations own want x)
    (t : ℕ) :
    IsLeast (clauseScores own want order B t) (4 * Fintype.card E + t * violations own want c) := by
  constructor
  · exact ⟨_,_,_,_,List.length_replicate,clauseUpper own want order B c t⟩
  rintro _ ⟨lab,front,back,passes,rfl,rfl⟩
  exact clauseLower own want order listed B lab front back passes _ (fun _ _ => least _)

theorem recoverAssignment {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (B : Scaffold R E)
    (lab : R ⊕ Rail E → Bool) (front back : Guard E) (passes : List (Pass E))
    (nonempty : 0 < passes.length) :
    ∃ P ∈ passes, 4 * Fintype.card E + passes.length * violations own want (decode own order P)
      ≤ clauseScore own want order B lab front back passes := by
  have h : passes.toFinset.Nonempty := by
    cases passes with
    | nil => simp at nonempty
    | cons x _ => exact ⟨x,by simp⟩
  obtain ⟨P,m,least⟩ := exists_min_image _ (fun P => violations own want (decode own order P)) h
  exact ⟨P,List.mem_toFinset.mp m,clauseLower own want order listed B lab front back passes _
    (fun Q hQ => least Q (List.mem_toFinset.mpr hQ))⟩

theorem repetitionFactor (α β : ℝ) (lo : 1 ≤ α) (gap : α < β) :
    ∃ h : ℕ, 0 < h ∧ ∀ m t u v s : ℕ, 0 < t → 0 < u → 4*m*h ≤ t →
    4*m + t*v ≤ s → (s : ℝ) ≤ α * (4*m + t*u) → (v : ℝ) ≤ β*u := by
  obtain ⟨h,a⟩ := exists_nat_gt (α / (β-α))
  have b : 0 < β - α := by linarith
  have c := (div_lt_iff₀ b).mp a
  have hp : (0:ℝ) < h := (div_pos (by linarith) b).trans a
  refine ⟨h,by exact_mod_cast hp,?_⟩
  intro m t u v s tp up ht small big
  have m0 : 0 ≤ (4:ℝ)*m := by positivity
  have t0 : 0 < (t : ℝ) := by exact_mod_cast tp
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast up
  have a1 : (4:ℝ)*m*h ≤ t := by exact_mod_cast ht
  have a2 : (4:ℝ)*m + t*v ≤ s := by exact_mod_cast small
  have a3 : (4:ℝ)*m*α ≤ (t:ℝ)*u*(β-α) := by
    calc
      _ ≤ 4*m*(h*(β-α)) := mul_le_mul_of_nonneg_left c.le m0
      _ = (4*m*h)*(β-α) := by ring
      _ ≤ t*u*(β-α) := mul_le_mul_of_nonneg_right
        (a1.trans (le_mul_of_one_le_right t0.le u1)) b.le
  apply le_of_mul_le_mul_left _ t0
  linarith

end
end CoverTransfer
