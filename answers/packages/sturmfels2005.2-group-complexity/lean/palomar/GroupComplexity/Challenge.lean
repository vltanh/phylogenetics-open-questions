import GroupComplexity.ChallengeDefs

noncomputable section

open scoped NNReal
open GroupComplexity

namespace GroupComplexityTarget

theorem subgroup_bound {G : Type*} [Group G] (H : Subgroup G) (n d : ℕ) :
    DegreeBound (Flow : Row n G → Prop) d → DegreeBound (Flow : Row n H → Prop) d := by
  sorry

theorem arity_bound {G : Type*} [Group G] (n d : ℕ) :
    DegreeBound (Flow : Row (n + 1) G → Prop) d → DegreeBound (Flow : Row n G → Prop) d := by
  sorry

theorem two_output_degree {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b)
    (d : ℕ) :
    DegreeBound (TwoOutput a b) d ↔
      orderOf (b * a⁻¹) = Fintype.card G ∨ 2 * orderOf (b * a⁻¹) ≤ d := by
  sorry

theorem matched_lift {G Q : Type*} [Group G] [Group Q] {n s : ℕ} (f : G →* Q)
    (hc : CentralKernel f) (a b : Fin s → Row n Q)
    (ha : ∀ j, Flow (a j)) (hb : ∀ j, Flow (b j))
    (m : Fin (n + 1) → Equiv.Perm (Fin s))
    (w : Fin s → Row n G) (hwa : ∀ j i, f (w j i) = a j i)
    (hm : ∀ j i, a j i = b (m i j) i) :
    MatchedBalance m w ↔ ∃ x y : Fin s → Row n G,
      (∀ j, Flow (x j) ∧ Flow (y j)) ∧
      (∀ j i, f (x j i) = a j i ∧ f (y j i) = b j i) ∧
      (∀ j i, x j i = y (m i j) i) := by
  sorry

theorem central_criterion {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) (hc : CentralKernel f) :
    EveryFiberLifts f ↔ KernelCondition f := by
  sorry

theorem central_degree {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) (hc : CentralKernel f) (hk : KernelCondition f)
    {n d : ℕ} (hn : 2 ≤ n) :
    DegreeBound (Flow : Row n G → Prop) d → DegreeBound (Flow : Row n Q → Prop) d := by
  sorry

theorem power_lift {G Q : Type*} [Group G] [Fintype G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) {n : ℕ} (hn : 2 ≤ n) (A B : Table n Q)
    (ha : Legal Flow A) (hb : Legal Flow B) (hm : SameMargins A B) :
    let M := Nat.card f.ker ^ n
    Lifts f (copyRows M A) (copyRows M B) := by
  sorry

theorem nonnegative_locus {G Q : Type*} [Group G] [Fintype G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) {n d : ℕ} (hn : 2 ≤ n) (hd : DegreeBound (Flow : Row n G → Prop) d)
    (x : Row n Q → ℝ≥0) : HasEquations x (fun A => A.card ≤ d) ↔ HasEquations x (fun _ => True) := by
  sorry

theorem degree_eight_fiber :
    (∀ T, S3Fiber T ↔ T = s3A ∨ T = s3B) ∧
      (∀ r ∈ s3A, r ∉ s3B) ∧ s3A.card = 8 ∧ s3B.card = 8 := by
  sorry

end GroupComplexityTarget
