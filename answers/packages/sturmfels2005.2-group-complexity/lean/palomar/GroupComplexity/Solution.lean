import GroupComplexity.Main

noncomputable section

open scoped NNReal
open GroupComplexity

namespace GroupComplexityTarget

theorem subgroup_bound {G : Type*} [Group G] (H : Subgroup G) (n d : ℕ) :
    DegreeBound (Flow : Row n G → Prop) d → DegreeBound (Flow : Row n H → Prop) d := by
  exact GroupComplexity.subgroup_bound H n d

theorem arity_bound {G : Type*} [Group G] (n d : ℕ) :
    DegreeBound (Flow : Row (n + 1) G → Prop) d → DegreeBound (Flow : Row n G → Prop) d := by
  exact GroupComplexity.arity_bound n d

theorem two_output_degree {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b)
    (d : ℕ) :
    DegreeBound (TwoOutput a b) d ↔
      orderOf (b * a⁻¹) = Fintype.card G ∨ 2 * orderOf (b * a⁻¹) ≤ d := by
  exact GroupComplexity.two_output_degree hab d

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
  exact GroupComplexity.matched_lift f hc a b ha hb m w hwa hm

theorem central_criterion {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) (hc : CentralKernel f) :
    EveryFiberLifts f ↔ KernelCondition f := by
  exact GroupComplexity.central_criterion f hs hc

theorem central_degree {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) (hc : CentralKernel f) (hk : KernelCondition f)
    {n d : ℕ} (hn : 2 ≤ n) :
    DegreeBound (Flow : Row n G → Prop) d → DegreeBound (Flow : Row n Q → Prop) d := by
  exact GroupComplexity.central_degree f hs hc hk hn

theorem power_lift {G Q : Type*} [Group G] [Fintype G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) {n : ℕ} (hn : 2 ≤ n) (A B : Table n Q)
    (ha : Legal Flow A) (hb : Legal Flow B) (hm : SameMargins A B) :
    let M := Nat.card f.ker ^ n
    Lifts f (copyRows M A) (copyRows M B) := by
  exact GroupComplexity.power_lift f hs hn A B ha hb hm

theorem nonnegative_locus {G Q : Type*} [Group G] [Fintype G] [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) {n d : ℕ} (hn : 2 ≤ n) (hd : DegreeBound (Flow : Row n G → Prop) d)
    (x : Row n Q → ℝ≥0) : HasEquations x (fun A => A.card ≤ d) ↔ HasEquations x (fun _ => True) := by
  exact GroupComplexity.nonnegative_locus f hs hn hd x

theorem degree_eight_fiber :
    (∀ T, S3Fiber T ↔ T = s3A ∨ T = s3B) ∧
      (∀ r ∈ s3A, r ∉ s3B) ∧ s3A.card = 8 ∧ s3B.card = 8 := by
  exact GroupComplexity.degree_eight_fiber

end GroupComplexityTarget
