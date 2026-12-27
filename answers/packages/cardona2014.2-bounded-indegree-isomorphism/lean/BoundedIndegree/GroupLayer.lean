import BoundedIndegree.Bounds

namespace BoundedIndegree

universe u v
variable {P : Type u} {C : Type v}

def transportFibers (q : P → C) (s : C ≃ C)
    (F : ∀ c, {p : P // q p = c} ≃ {p : P // q p = s c}) : P ≃ P :=
  (Equiv.sigmaFiberEquiv q).permCongr (Equiv.sigmaCongr s F)

theorem transportFibers_source (q : P → C) (s : C ≃ C)
    (F : ∀ c, {p : P // q p = c} ≃ {p : P // q p = s c}) (p : P) :
    q (transportFibers q s F p) = s (q p) :=
  (F (q p) ⟨p, rfl⟩).property

def restrictTransport (q : P → C) (s : C ≃ C) (p : P ≃ P)
    (h : ∀ x, q (p x) = s (q x)) (c : C) :
    {x : P // q x = c} ≃ {x : P // q x = s c} where
  toFun x := ⟨p x.1, (h x.1).trans (congrArg s x.property)⟩
  invFun y := ⟨p.symm y.1, by
    apply s.injective
    have hy := h (p.symm y.1)
    rw [p.apply_symm_apply] at hy
    exact hy.symm.trans y.property⟩
  left_inv x := by apply Subtype.ext; exact p.symm_apply_apply x.1
  right_inv y := by apply Subtype.ext; exact p.apply_symm_apply y.1

/-- The projection of the source-compatible lift group is exactly the count stabilizer. -/
theorem compatible_iff_fiber_counts [Fintype P] [DecidableEq C]
    (q : P → C) (s : C ≃ C) :
    (∃ p : P ≃ P, ∀ x, q (p x) = s (q x)) ↔
      ∀ c, Fintype.card {x : P // q x = c} =
        Fintype.card {x : P // q x = s c} := by
  classical
  constructor
  · rintro ⟨p, hp⟩ c
    exact Fintype.card_congr (restrictTransport q s p hp c)
  · intro h
    let F (c : C) : {x : P // q x = c} ≃ {x : P // q x = s c} :=
      Fintype.equivOfCardEq (h c)
    exact ⟨transportFibers q s F, transportFibers_source q s F⟩

def SourceKernel (q : P → C) := {p : P ≃ P // ∀ x, q (p x) = q x}

def glueFibers (q : P → C) (F : ∀ c, {p : P // q p = c} ≃ {p : P // q p = c}) :
    P ≃ P :=
  (Equiv.sigmaFiberEquiv q).permCongr (Equiv.sigmaCongrRight F)

theorem glueFibers_at (q : P → C)
    (F : ∀ c, {p : P // q p = c} ≃ {p : P // q p = c})
    {c : C} (x : {p : P // q p = c}) : glueFibers q F x.1 = (F c x).1 := by
  rcases x with ⟨x, rfl⟩
  rfl

theorem glueFibers_source (q : P → C)
    (F : ∀ c, {p : P // q p = c} ≃ {p : P // q p = c}) (x : P) :
    q (glueFibers q F x) = q x := (F (q x) ⟨x, rfl⟩).property

/-- Exact kernel/product equivalence; no gluing or product formula is assumed. -/
def kernelProductEquiv (q : P → C) :
    SourceKernel q ≃ (∀ c, {p : P // q p = c} ≃ {p : P // q p = c}) where
  toFun p c := fiberAction q p.1 p.property c
  invFun F := ⟨glueFibers q F, glueFibers_source q F⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv F := by
    funext c
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact glueFibers_at q F x

theorem kernel_product_bijective (q : P → C) :
    Function.Bijective (fun p : SourceKernel q => fun c =>
      fiberAction q p.1 p.property c) := (kernelProductEquiv q).bijective

/-- Fiber restriction respects composition, so the kernel equivalence is multiplicative. -/
theorem fiberAction_trans (q : P → C) (p r : P ≃ P)
    (hp : ∀ x, q (p x) = q x) (hr : ∀ x, q (r x) = q x) (c : C) :
    fiberAction q (p.trans r) (fun x => (hr (p x)).trans (hp x)) c =
      (fiberAction q p hp c).trans (fiberAction q r hr c) := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rfl

/-- Two lifts of the same old permutation differ by an element of the fiber kernel. -/
theorem compatible_factorization (q : P → C) (s : C ≃ C) (p r : P ≃ P)
    (hp : ∀ x, q (p x) = s (q x)) (hr : ∀ x, q (r x) = s (q x)) :
    ∀ x, q ((p.trans r.symm) x) = q x := by
  intro x
  apply s.injective
  have h := hr (r.symm (p x))
  rw [r.apply_symm_apply] at h
  exact h.symm.trans (hp x)

/-- Keeping old vertices and ports together makes the action on pairs faithful. -/
theorem pair_action_faithful {V : Type u} (p r : V ≃ V)
    (h : ∀ x y, (p x, p y) = (r x, r y)) : p = r := by
  apply Equiv.ext
  intro x
  exact congrArg Prod.fst (h x x)

end BoundedIndegree
