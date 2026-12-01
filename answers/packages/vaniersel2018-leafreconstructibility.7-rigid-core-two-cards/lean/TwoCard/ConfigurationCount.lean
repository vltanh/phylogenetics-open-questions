import TwoCard.StubChart
import TwoCard.PairingCount

/-! Exact configuration fibres and canonical cubic-core coordinates.
The reduced pairing is the one constructed by actual deletion/suppression
in Pairing and StubChart.  Its constant fibre size is proved, not assumed. -/

namespace TwoCard
open scoped BigOperators

-- BEGIN CONFIGURATION COUNT SHARED DEFINITIONS
abbrev CanonicalCore (Internal Label : Type*) :=
  Fin (Nat.card Internal-Nat.card Label) × Fin 3

abbrev ParentChoices (Internal Label : Type*) :=
  (Label↪Internal) × (Label→Fin 3)
-- END CONFIGURATION COUNT SHARED DEFINITIONS

noncomputable def markedFibreEquiv {Core Label : Type*} (Q : Pairing Core) :
    {M : MarkedPairing Core Label // M.pairing=Q} ≃ FixedMarks Q Label where
  toFun M := ⟨M.1.ends,by intro i; rw [← M.2]; exact M.1.paired i⟩
  invFun E := ⟨⟨Q,E.1,E.2⟩,rfl⟩
  left_inv M := by
    apply Subtype.ext
    apply MarkedPairing.ext M.2.symm
    intro t
    rfl
  right_inv E := by apply Subtype.ext; rfl

noncomputable def fixedReduction {Internal Label : Type*}
    {p : Label↪Internal} {κ : Label→Fin 3} (A : OriginalAt p κ) : Pairing (StubCore p) :=
  A.toRegular.reduce.pairing

noncomputable def fixedReductionFibreEquiv {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (Q : Pairing (StubCore p)) :
    {A : OriginalAt p κ // fixedReduction A=Q} ≃ FixedMarks Q Label :=
  (Equiv.subtypeEquiv
    ((OriginalAt.regularEquiv p κ).trans (regularSpliceEquiv (StubCore p) Label))
    (fun _ => Iff.rfl)).trans (markedFibreEquiv Q)

private noncomputable def finiteLinearOrder (S : Type*) [Fintype S] : LinearOrder S :=
  LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective

theorem fixed_reduction_fibre_count {Internal Label : Type*}
    [Fintype Internal] [Fintype Label]
    (p : Label↪Internal) (κ : Label→Fin 3) (Q : Pairing (StubCore p)) :
    Nat.card {A : OriginalAt p κ // fixedReduction A=Q} =
      (Nat.card (StubCore p)/2).descFactorial (Nat.card Label)*2^(Nat.card Label) := by
  classical
  letI : LinearOrder (StubCore p) := finiteLinearOrder (StubCore p)
  exact (Nat.card_congr (fixedReductionFibreEquiv p κ Q)).trans (marked_edge_count Q)

/-- Canonical relabelling is performed on whole cubic vertices and then
on their three stubs, preserving the vertex grouping. -/
noncomputable def canonicalCoreEquiv {Internal Label : Type*}
    [Fintype Internal] [Fintype Label] (p : Label↪Internal) :
    StubCore p ≃ CanonicalCore Internal Label := by
  classical
  let e : FreeVertex p ≃ Fin (Nat.card Internal-Nat.card Label) :=
    Fintype.equivFinOfCardEq (by
      simpa only [Nat.card_eq_fintype_card] using freeVertex_card p)
  exact Equiv.prodCongr e (Equiv.refl (Fin 3))

/-- A regular original pairing is exactly independent parent/stub choices
and a marked pairing on one fixed canonical cubic vertex set. -/
noncomputable def originalCanonicalEquiv (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] :
    {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
      ParentChoices Internal Label × MarkedPairing (CanonicalCore Internal Label) Label :=
  (originalPairingEquiv Internal Label).trans
    ((Equiv.sigmaEquivProdOfEquiv (fun p =>
      (Equiv.sigmaCongrRight (fun _κ : Label→Fin 3 =>
        markedPairingCongr (Label:=Label) (canonicalCoreEquiv p))).trans
        (Equiv.sigmaEquivProd (Label→Fin 3)
          (MarkedPairing (CanonicalCore Internal Label) Label)))).trans
      (Equiv.prodAssoc (Label↪Internal) (Label→Fin 3)
        (MarkedPairing (CanonicalCore Internal Label) Label)).symm)

theorem original_canonical_bijection (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] :
    Nonempty
      ({P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
        ParentChoices Internal Label × MarkedPairing (CanonicalCore Internal Label) Label) :=
  ⟨originalCanonicalEquiv Internal Label⟩

noncomputable def canonicalReduction {Internal Label : Type*}
    [Fintype Internal] [Fintype Label]
    (P : {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P}) :
    Pairing (CanonicalCore Internal Label) :=
  ((originalCanonicalEquiv Internal Label) P).2.pairing

private noncomputable def productFibreEquiv {A Core Label : Type*} (Q : Pairing Core) :
    {v : A×MarkedPairing Core Label // v.2.pairing=Q} ≃ A×FixedMarks Q Label where
  toFun v := (v.1.1,(markedFibreEquiv Q) ⟨v.1.2,v.2⟩)
  invFun v := ⟨(v.1,((markedFibreEquiv Q).symm v.2).1),
    ((markedFibreEquiv Q).symm v.2).2⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext rfl
    exact congrArg Subtype.val ((markedFibreEquiv Q).symm_apply_apply ⟨v.1.2,v.2⟩)
  right_inv v := by
    apply Prod.ext rfl
    exact (markedFibreEquiv Q).apply_symm_apply v.2

noncomputable def canonicalReductionFibreEquiv (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] (Q : Pairing (CanonicalCore Internal Label)) :
    {P : {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} //
      canonicalReduction P=Q} ≃
      ParentChoices Internal Label × FixedMarks Q Label :=
  (Equiv.subtypeEquiv (originalCanonicalEquiv Internal Label) (fun _ => Iff.rfl)).trans
    (productFibreEquiv Q)

theorem canonical_core_card (Internal Label : Type*) :
    Nat.card (CanonicalCore Internal Label)=3*(Nat.card Internal-Nat.card Label) := by
  simp only [CanonicalCore,Nat.card_prod,Nat.card_fin]
  omega

theorem canonical_reduction_fibre_count (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] (Q : Pairing (CanonicalCore Internal Label)) :
    Nat.card
      {P : {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} //
        canonicalReduction P=Q} =
      (Nat.card Internal).descFactorial (Nat.card Label)*3^(Nat.card Label)*
        ((3*(Nat.card Internal-Nat.card Label)/2).descFactorial (Nat.card Label)*
          2^(Nat.card Label)) := by
  classical
  letI : LinearOrder (CanonicalCore Internal Label) :=
    finiteLinearOrder (CanonicalCore Internal Label)
  calc
    _ = Nat.card (ParentChoices Internal Label)*Nat.card (FixedMarks Q Label) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (canonicalReductionFibreEquiv Internal Label Q)
    _ = _ := by
      rw [parent_stub_choices_card,marked_edge_count,canonical_core_card]

/-- This is the exact constant-fibre assertion for the actual suppression
map.  It yields a uniform reduced pairing whenever the event is nonempty. -/
theorem canonical_reduction_uniform (Internal Label : Type*)
    [Fintype Internal] [Fintype Label]
    (P Q : Pairing (CanonicalCore Internal Label)) :
    Nat.card
      {A : {A : Pairing (OriginalStubs Internal Label) // OriginalEvent A} //
        canonicalReduction A=P} =
    Nat.card
      {A : {A : Pairing (OriginalStubs Internal Label) // OriginalEvent A} //
        canonicalReduction A=Q} := by
  rw [canonical_reduction_fibre_count,canonical_reduction_fibre_count]

theorem marked_pairing_count (Core Label : Type*) [Fintype Core] [Fintype Label] :
    Nat.card (MarkedPairing Core Label) =
      Nat.card (Pairing Core)*
        ((Nat.card Core/2).descFactorial (Nat.card Label)*2^(Nat.card Label)) := by
  classical
  letI : LinearOrder Core := finiteLinearOrder Core
  letI : Fintype (Pairing Core) := Fintype.ofFinite _
  calc
    Nat.card (MarkedPairing Core Label)=
        ∑ Q : Pairing Core, Nat.card (FixedMarks Q Label) :=
      (Nat.card_congr (markedPairingSigmaEquiv Core Label)).trans Nat.card_sigma
    _ = ∑ _Q : Pairing Core,
        ((Nat.card Core/2).descFactorial (Nat.card Label)*2^(Nat.card Label)) := by
      apply Finset.sum_congr rfl
      intro Q _
      exact marked_edge_count Q
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- All parent and marking factors in the original regular-event count
are derived.  The remaining factor is the number of cubic core pairings. -/
theorem original_event_count (Internal Label : Type*) [Fintype Internal] [Fintype Label] :
    Nat.card {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} =
      (Nat.card Internal).descFactorial (Nat.card Label)*3^(Nat.card Label)*
        Nat.card (Pairing (CanonicalCore Internal Label))*
        ((3*(Nat.card Internal-Nat.card Label)/2).descFactorial (Nat.card Label)*
          2^(Nat.card Label)) := by
  calc
    _ = Nat.card (ParentChoices Internal Label)*
        Nat.card (MarkedPairing (CanonicalCore Internal Label) Label) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (originalCanonicalEquiv Internal Label)
    _ = _ := by
      rw [parent_stub_choices_card,marked_pairing_count,canonical_core_card]
      ring

end TwoCard
