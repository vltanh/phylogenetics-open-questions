import BoundedIndegree.Defs

namespace BoundedIndegree

universe u v w

variable {P : Type u} {B : Type v}

theorem quotientMap_spec (q : P → B) (hq : Function.Surjective q)
    (p : P ≃ P) (hp : TargetPreserving q p) (x : P) :
    quotientMap q hq p (q x) = q (p x) := by
  exact (hp _ x).1 (Classical.choose_spec (hq (q x)))

theorem quotientMap_bijective (q : P → B) (hq : Function.Surjective q)
    (p : P ≃ P) (hp : TargetPreserving q p) :
    Function.Bijective (quotientMap q hq p) := by
  constructor
  · intro b c h
    obtain ⟨x, rfl⟩ := hq b
    obtain ⟨y, rfl⟩ := hq c
    exact (hp x y).2 (by simpa only [quotientMap_spec q hq p hp] using h)
  · intro b
    obtain ⟨x, rfl⟩ := hq b
    refine ⟨q (p.symm x), ?_⟩
    rw [quotientMap_spec q hq p hp]
    simp

noncomputable def quotientEquiv (q : P → B) (hq : Function.Surjective q)
    (p : P ≃ P) (hp : TargetPreserving q p) : B ≃ B :=
  Equiv.ofBijective (quotientMap q hq p) (quotientMap_bijective q hq p hp)

theorem quotientEquiv_spec (q : P → B) (hq : Function.Surjective q)
    (p : P ≃ P) (hp : TargetPreserving q p) (x : P) :
    quotientEquiv q hq p hp (q x) = q (p x) :=
  quotientMap_spec q hq p hp x

theorem quotientEquiv_unique (q : P → B) (hq : Function.Surjective q)
    (p : P ≃ P) (hp : TargetPreserving q p) (t : B ≃ B)
    (ht : ∀ x, t (q x) = q (p x)) : t = quotientEquiv q hq p hp := by
  apply Equiv.ext
  intro b
  obtain ⟨x, rfl⟩ := hq b
  rw [ht x, quotientEquiv_spec]

variable {A : Type w} {R : A → B → Prop}

theorem target_surjective (hcover : ∀ b, ∃ a, R a b) :
    Function.Surjective (@portTarget A B R) := by
  intro b
  obtain ⟨a, ha⟩ := hcover b
  exact ⟨⟨(a, b), ha⟩, rfl⟩

theorem quotient_preserves_incidence (hcover : ∀ b, ∃ a, R a b)
    (s : A ≃ A) (p : IncidencePort R ≃ IncidencePort R)
    (hs : ∀ x, portSource (p x) = s (portSource x))
    (ht : TargetPreserving (@portTarget A B R) p) :
    BipartitePreserves R s
      (quotientEquiv portTarget (target_surjective hcover) p ht) := by
  let t := quotientEquiv portTarget (target_surjective hcover) p ht
  intro a b
  constructor
  · intro hab
    let x : IncidencePort R := ⟨(a, b), hab⟩
    have hh : R (portSource (p x)) (portTarget (p x)) := (p x).property
    have hh' := quotientEquiv_spec portTarget (target_surjective hcover) p ht x
    change t (portTarget x) = portTarget (p x) at hh'
    rw [hs x, ← hh'] at hh
    exact hh
  · intro hab
    let y : IncidencePort R := ⟨(s a, t b), hab⟩
    let x : IncidencePort R := p.symm y
    have hpx : p x = y := p.apply_symm_apply y
    have hsa : portSource x = a := by
      apply s.injective
      rw [← hs x, hpx]
      rfl
    have htb : portTarget x = b := by
      apply t.injective
      change quotientEquiv portTarget (target_surjective hcover) p ht
        (portTarget x) = t b
      rw [quotientEquiv_spec, hpx]
      rfl
    have hx : R (portSource x) (portTarget x) := x.property
    simpa only [hsa, htb] using hx

def liftPorts (s : A ≃ A) (t : B ≃ B) (h : BipartitePreserves R s t) :
    IncidencePort R ≃ IncidencePort R where
  toFun x := ⟨(s (portSource x), t (portTarget x)), (h _ _).1 x.property⟩
  invFun y := ⟨(s.symm (portSource y), t.symm (portTarget y)),
    (h _ _).2 (by simpa only [Equiv.apply_symm_apply] using
      (show R (portSource y) (portTarget y) from y.property))⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (s.symm_apply_apply _) (t.symm_apply_apply _)
  right_inv y := by
    apply Subtype.ext
    exact Prod.ext (s.apply_symm_apply _) (t.apply_symm_apply _)

theorem liftPorts_source (s : A ≃ A) (t : B ≃ B)
    (h : BipartitePreserves R s t) (x : IncidencePort R) :
    portSource (liftPorts s t h x) = s (portSource x) := rfl

theorem liftPorts_target (s : A ≃ A) (t : B ≃ B)
    (h : BipartitePreserves R s t) :
    TargetPreserving (@portTarget A B R) (liftPorts s t h) := by
  intro x y
  change portTarget x = portTarget y ↔ t (portTarget x) = t (portTarget y)
  exact t.injective.eq_iff.symm

theorem quotient_of_lift (hcover : ∀ b, ∃ a, R a b)
    (s : A ≃ A) (t : B ≃ B) (h : BipartitePreserves R s t) :
    quotientEquiv portTarget (target_surjective hcover) (liftPorts s t h)
      (liftPorts_target s t h) = t := by
  symm
  apply quotientEquiv_unique
  intro x
  rfl

theorem lift_unique (s : A ≃ A) (t : B ≃ B) (h : BipartitePreserves R s t)
    (p : IncidencePort R ≃ IncidencePort R)
    (hs : ∀ x, portSource (p x) = s (portSource x))
    (ht : ∀ x, portTarget (p x) = t (portTarget x)) : p = liftPorts s t h := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (hs x) (ht x)

/-- Exact stage extension, including arbitrary old/new and new/new arcs. -/
theorem extension_exact (hcover : ∀ b, ∃ a, R a b)
    (E : (A ⊕ B) → (A ⊕ B) → Prop) (s : A ≃ A) :
    (∃ t : B ≃ B, BipartitePreserves R s t ∧
      Preserves E (Equiv.sumCongr s t)) ↔
    (∃ p : IncidencePort R ≃ IncidencePort R,
      (∀ x, portSource (p x) = s (portSource x)) ∧
      ∃ ht : TargetPreserving (@portTarget A B R) p,
        Preserves E (Equiv.sumCongr s
          (quotientEquiv portTarget (target_surjective hcover) p ht))) := by
  constructor
  · rintro ⟨t, hR, hE⟩
    refine ⟨liftPorts s t hR, liftPorts_source s t hR,
      liftPorts_target s t hR, ?_⟩
    rw [quotient_of_lift hcover s t hR]
    exact hE
  · rintro ⟨p, hs, ht, hE⟩
    exact ⟨quotientEquiv portTarget (target_surjective hcover) p ht,
      quotient_preserves_incidence hcover s p hs ht, hE⟩

end BoundedIndegree
