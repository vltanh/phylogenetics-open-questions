module

public import ExtraTaxon.Complete

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X Y S T : Type}

def moveBlocks (e : X ≃ Y) (P : Setoid X) :
    Quotient P ≃ Quotient (movePartition e P) where
  toFun := Quotient.map e (by
    intro a b hab
    change P (e.symm (e a)) (e.symm (e b))
    simpa using hab)
  invFun := Quotient.map e.symm (fun _ _ h => h)
  left_inv B := Quotient.inductionOn B fun x => by
    simp only [Quotient.map_mk,Equiv.symm_apply_apply]
  right_inv C := Quotient.inductionOn C fun y => by
    simp only [Quotient.map_mk,Equiv.apply_symm_apply]

theorem move_refines (e : X ≃ Y) (g : S ≃ T) (P : Setoid X) (χ : X → S) :
    movePartition e P ≤ Setoid.ker (patternPerm e g χ) ↔ P ≤ Setoid.ker χ := by
  constructor
  · intro h x y hxy
    have he := h (x := e x) (y := e y)
      (show P (e.symm (e x)) (e.symm (e y)) by simpa using hxy)
    change g (χ (e.symm (e x))) = g (χ (e.symm (e y))) at he
    simpa using he
  · intro h x y hxy
    exact congrArg g (h (show P (e.symm x) (e.symm y) from hxy))

theorem permute_pairing {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (x y : I → ℝ) : pairing (permute e x) (permute e y) = pairing x y := by
  symm
  exact Fintype.sum_equiv e _ _ (fun i => by simp [permute])

theorem permute_unit {I J : Type} (e : I ≃ J) (i : I) :
    permute e (unitPoint i) = unitPoint (e i) := by
  funext j
  simp [permute,unitPoint,Equiv.symm_apply_eq]

variable [Fintype X] [Fintype Y]

theorem move_law (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ) (h : ∀ s, ρ (g s) = π s)
    (P : Setoid X) (χ : X → S) :
    law ρ (movePartition e P) (patternPerm e g χ) = law π P χ := by
  by_cases he : P ≤ Setoid.ker χ
  · rw [law,law,dite_eq_left he,dite_eq_left ((move_refines e g P χ).mpr he)]
    symm
    refine Fintype.prod_equiv (moveBlocks e P) _ _ ?_
    intro B
    refine Quotient.inductionOn B ?_
    intro x
    change π (χ x) = ρ (g (χ (e.symm (e x))))
    rw [Equiv.symm_apply_apply,h]
  · rw [law_vanish π P χ he, law_vanish ρ _ _ (fun hs => he ((move_refines e g P χ).mp hs))]

theorem permute_law (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (P : Setoid X) :
    permute (patternPerm e g) (law π P) = law ρ (movePartition e P) := by
  funext ψ
  obtain ⟨χ,rfl⟩ := (patternPerm e g).surjective ψ
  simp [permute,move_law e g π ρ h]

theorem move_span (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (x : (X → S) → ℝ) (hx : x ∈ modelSpace X π) :
    permute (patternPerm e g) x ∈ modelSpace Y ρ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨P,rfl⟩
    rw [permute_law e g π ρ h]
    exact Submodule.subset_span ⟨_,rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ r hu


variable [Fintype S] [Fintype T]

/-- `thm:covariance` Relabeling leaves and states transports the residual map. -/
theorem equations_covariant (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (x : (X → S) → ℝ) :
    equations Y ρ (permute (patternPerm e g) x) =
      permute (patternPerm e g) (equations X π x) := by
  apply equations_unique
  · rw [← map_sub]
    exact move_span e g π ρ h _ (projection_properties π x).1
  · intro u hu
    have hb := move_span e.symm g.symm ρ π
      (fun t => by rw [← h,Equiv.apply_symm_apply]) _ hu
    have hh := (projection_properties π x).2 _ hb
    rw [← permute_pairing (patternPerm e g)] at hh
    have he : permute (patternPerm e g) (permute (patternPerm e.symm g.symm) u) = u := by
      funext ψ
      exact congrArg u ((patternPerm e g).apply_symm_apply ψ)
    rwa [he] at hh

/-- `thm:covariance` Transporting weights and patterns preserves entries. -/
theorem entry_covariant (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (χ ψ : X → S) :
    entry ρ (patternPerm e g χ) (patternPerm e g ψ) = entry π χ ψ := by
  rw [entry, ← permute_unit, equations_covariant e g π ρ h]
  simp [permute,entry]


omit [Fintype S] in
theorem same_table (χ ψ : X → S) (φ ω : Y → S)
    (h : frequencyTable χ ψ = frequencyTable φ ω) :
    ∃ e : X ≃ Y, patternPerm e (Equiv.refl S) χ = φ ∧
      patternPerm e (Equiv.refl S) ψ = ω := by
  let u := fun i => (χ i, ψ i)
  let v := fun i => (φ i, ω i)
  have eq (p : S × S) : Fintype.card {i // u i = p} = Fintype.card {i // v i = p} := by
    obtain ⟨s,t⟩ := p
    have a : {i // u i = (s,t)} ≃ {i // χ i = s ∧ ψ i = t} :=
      Equiv.subtypeEquivRight (fun _ => Prod.mk.injEq .. |>.to_iff)
    have b : {i // v i = (s,t)} ≃ {i // φ i = s ∧ ω i = t} :=
      Equiv.subtypeEquivRight (fun _ => Prod.mk.injEq .. |>.to_iff)
    exact (Fintype.card_congr a).trans
      ((congrFun (congrFun h s) t).trans (Fintype.card_congr b).symm)
  let d := fun p => Fintype.equivOfCardEq (eq p)
  let e : X ≃ Y := Equiv.ofFiberEquiv (f := u) (g := v) d
  have he (y : Y) : u (e.symm y) = v y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [Equiv.symm_apply_apply]
    exact (d (u x) ⟨x,rfl⟩).property.symm
  exact ⟨e, funext (fun y => congrArg Prod.fst (he y)), funext (fun y => congrArg Prod.snd (he y))⟩

/-- `thm:covariance` Joint frequency tables determine entries. -/
theorem entry_table (π : S → ℝ) (χ ψ : X → S) (φ ω : Y → S)
    (h : frequencyTable χ ψ = frequencyTable φ ω) :
    entry π χ ψ = entry π φ ω := by
  obtain ⟨e,rfl,rfl⟩ := same_table _ _ _ _ h
  exact (entry_covariant e (Equiv.refl S) π π (fun _ => rfl) χ ψ).symm

end ExtraTaxon
