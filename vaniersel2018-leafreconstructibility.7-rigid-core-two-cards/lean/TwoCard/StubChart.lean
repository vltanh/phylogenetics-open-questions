import TwoCard.Pairing

/-! Exact original-stub chart.  Parent choices and leaf-adjacent stubs are
uniquely recovered from a pairing.  This proves the bridge from the
literal configuration event to the generic splice equivalence. -/

namespace TwoCard

-- BEGIN STUB CHART SHARED DEFINITIONS
abbrev OriginalStubs (Internal Label : Type*) := Label⊕(Internal×Fin 3)

def FreeVertex {Internal Label : Type*} (p : Label↪Internal) :=
  {v : Internal // v∉Set.range p}

abbrev StubCore {Internal Label : Type*} (p : Label↪Internal) :=
  FreeVertex p × Fin 3

def coreStub {Internal Label : Type*} {p : Label↪Internal} (c : StubCore p) :
    OriginalStubs Internal Label := .inr (c.1.1,c.2)

/-- The two remaining parent stubs in increasing order. -/
def remaining (k : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if k=2 then 1 else 2) else (if k=0 then 1 else 0)

structure OriginalAt {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) where
  pairing : Pairing (OriginalStubs Internal Label)
  leaf_mate : ∀ i, pairing.mate (.inl i)=.inr (p i,κ i)
  outer_core : ∀ t : Label×Bool, ∃ c : StubCore p,
    pairing.mate (.inr (p t.1,remaining (κ t.1) t.2))=coreStub c

/-- The primitive configuration event: leaf stubs have distinct internal
parents, and each of the other two parent stubs meets a nonparent stub. -/
def OriginalEvent {Internal Label : Type*}
    (P : Pairing (OriginalStubs Internal Label)) : Prop :=
  ∃ (p : Label↪Internal) (κ : Label→Fin 3),
    (∀ i, P.mate (.inl i)=.inr (p i,κ i)) ∧
    (∀ t : Label×Bool, ∃ c : StubCore p,
      P.mate (.inr (p t.1,remaining (κ t.1) t.2))=coreStub c)

abbrev OriginalData (Internal Label : Type*) :=
  Σ p : Label↪Internal, Σ κ : Label→Fin 3, OriginalAt p κ
-- END STUB CHART SHARED DEFINITIONS

theorem remaining_ne (k : Fin 3) (b : Bool) : remaining k b≠k := by
  fin_cases k <;> cases b <;> decide

theorem remaining_injective (k : Fin 3) : Function.Injective (remaining k) := by
  intro b c h
  fin_cases k <;> cases b <;> cases c <;> simp [remaining] at h ⊢

theorem remaining_exhaustive (k j : Fin 3) : j=k ∨ ∃ b, remaining k b=j := by
  fin_cases k <;> fin_cases j <;> decide

/-- Local port convention: the leaf is port 3, its chosen parent stub is
port 2, and the two ordered residual stubs are ports 0 and 1. -/
def portChart (k : Fin 3) : Unit⊕Fin 3 ≃ Fin 4 where
  toFun s := match s with
    | .inl _ => 3
    | .inr j => if j=k then 2 else if j=remaining k false then 0 else 1
  invFun a :=
    if a=3 then .inl ()
    else if a=2 then .inr k
    else if a=0 then .inr (remaining k false) else .inr (remaining k true)
  left_inv := by
    intro s
    cases s with
    | inl u => cases u; fin_cases k <;> decide
    | inr j => fin_cases k <;> fin_cases j <;> decide
  right_inv := by
    intro a
    fin_cases k <;> fin_cases a <;> decide

@[simp] theorem portChart_leaf (k : Fin 3) : portChart k (.inl ())=3 := rfl

@[simp] theorem portChart_selected (k : Fin 3) : portChart k (.inr k)=2 := by
  simp [portChart]

@[simp] theorem portChart_remaining (k : Fin 3) (b : Bool) :
    portChart k (.inr (remaining k b))=outerPort b := by
  fin_cases k <;> cases b <;> decide

private def vertexForget {Internal Label : Type*} (p : Label↪Internal) :
    FreeVertex p⊕Label → Internal
  | .inl v => v.1
  | .inr i => p i

private theorem vertexForget_bijective {Internal Label : Type*}
    (p : Label↪Internal) : Function.Bijective (vertexForget p) := by
  constructor
  · intro x y h
    cases x with
    | inl v =>
      cases y with
      | inl w =>
        have hv : v=w := Subtype.ext h
        cases hv
        rfl
      | inr i => exact False.elim (v.2 ⟨i,h.symm⟩)
    | inr i =>
      cases y with
      | inl v => exact False.elim (v.2 ⟨i,h⟩)
      | inr j => exact congrArg Sum.inr (p.injective h)
  · intro v
    by_cases h : v∈Set.range p
    · obtain ⟨i,rfl⟩ := h
      exact ⟨.inr i,rfl⟩
    · exact ⟨.inl ⟨v,h⟩,rfl⟩

noncomputable def vertexChart {Internal Label : Type*} (p : Label↪Internal) :
    Internal ≃ FreeVertex p⊕Label :=
  (Equiv.ofBijective (vertexForget p) (vertexForget_bijective p)).symm

@[simp] theorem vertexChart_free {Internal Label : Type*}
    (p : Label↪Internal) (v : FreeVertex p) : vertexChart p v.1=.inl v := by
  apply (vertexChart p).symm.injective
  change (vertexChart p).symm (vertexChart p v.1)=v.1
  exact (vertexChart p).symm_apply_apply v.1

@[simp] theorem vertexChart_parent {Internal Label : Type*}
    (p : Label↪Internal) (i : Label) : vertexChart p (p i)=.inr i := by
  apply (vertexChart p).symm.injective
  change (vertexChart p).symm (vertexChart p (p i))=p i
  exact (vertexChart p).symm_apply_apply (p i)

private def shuffle (A B C : Type*) : A⊕(B⊕C) ≃ B⊕(A⊕C) where
  toFun
    | .inl a => .inr (.inl a)
    | .inr (.inl b) => .inl b
    | .inr (.inr c) => .inr (.inr c)
  invFun
    | .inl b => .inr (.inl b)
    | .inr (.inl a) => .inl a
    | .inr (.inr c) => .inr (.inr c)
  left_inv := by intro s; rcases s with a | (b | c) <;> rfl
  right_inv := by intro s; rcases s with b | (a | c) <;> rfl

private def labelChart {Label : Type*} (κ : Label→Fin 3) :
    Label⊕(Label×Fin 3) ≃ Label×Fin 4 where
  toFun
    | .inl i => (i,portChart (κ i) (.inl ()))
    | .inr (i,k) => (i,portChart (κ i) (.inr k))
  invFun p := match (portChart (κ p.1)).symm p.2 with
    | .inl _ => .inl p.1
    | .inr k => .inr (p.1,k)
  left_inv := by
    intro s
    rcases s with i | ⟨i,k⟩ <;> simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨i,k⟩
    change (match (portChart (κ i)).symm k with
      | .inl _ => (i,portChart (κ i) (.inl ()))
      | .inr j => (i,portChart (κ i) (.inr j)))=(i,k)
    cases h : (portChart (κ i)).symm k with
    | inl u =>
      cases u
      have hk : portChart (κ i) (.inl ())=k := by
        rw [← h]
        exact (portChart (κ i)).apply_symm_apply k
      exact congrArg (fun a => (i,a)) hk
    | inr j =>
      have hk : portChart (κ i) (.inr j)=k := by
        rw [← h]
        exact (portChart (κ i)).apply_symm_apply k
      exact congrArg (fun a => (i,a)) hk

/-- The chart is a composition of literal equivalences on vertices,
stubs, and the four local ports. -/
noncomputable def stubChart {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) :
    OriginalStubs Internal Label ≃ StubCore p⊕(Label×Fin 4) :=
  (Equiv.sumCongr (Equiv.refl Label)
    (Equiv.prodCongr (vertexChart p) (Equiv.refl (Fin 3)))).trans
  ((Equiv.sumCongr (Equiv.refl Label)
    (Equiv.sumProdDistrib (FreeVertex p) Label (Fin 3))).trans
  ((shuffle Label (StubCore p) (Label×Fin 3)).trans
    (Equiv.sumCongr (Equiv.refl (StubCore p)) (labelChart κ))))

@[simp] theorem stubChart_leaf {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (i : Label) :
    stubChart p κ (.inl i)=.inr (i,3) := rfl

@[simp] theorem stubChart_core {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (c : StubCore p) :
    stubChart p κ (coreStub c)=.inl c := by
  rcases c with ⟨v,k⟩
  simp [stubChart,coreStub,shuffle,vertexChart_free]

theorem stubChart_parent {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (i : Label) (k : Fin 3) :
    stubChart p κ (.inr (p i,k))=.inr (i,portChart (κ i) (.inr k)) := by
  simp [stubChart,shuffle,labelChart,vertexChart_parent]

@[simp] theorem stubChart_selected {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (i : Label) :
    stubChart p κ (.inr (p i,κ i))=.inr (i,2) := by
  rw [stubChart_parent,portChart_selected]

@[simp] theorem stubChart_remaining {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (t : Label×Bool) :
    stubChart p κ (.inr (p t.1,remaining (κ t.1) t.2))=outer t := by
  rw [stubChart_parent,portChart_remaining]
  rfl

@[simp] theorem stubChart_symm_leaf {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (i : Label) :
    (stubChart p κ).symm (.inr (i,3))=.inl i := by
  apply (stubChart p κ).injective
  rw [Equiv.apply_symm_apply,stubChart_leaf]

@[simp] theorem stubChart_symm_selected {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (i : Label) :
    (stubChart p κ).symm (.inr (i,2))=.inr (p i,κ i) := by
  apply (stubChart p κ).injective
  rw [Equiv.apply_symm_apply,stubChart_selected]

@[simp] theorem stubChart_symm_remaining {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (t : Label×Bool) :
    (stubChart p κ).symm (outer t)=.inr (p t.1,remaining (κ t.1) t.2) := by
  apply (stubChart p κ).injective
  rw [Equiv.apply_symm_apply,stubChart_remaining]

@[simp] theorem stubChart_symm_core {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) (c : StubCore p) :
    (stubChart p κ).symm (.inl c)=coreStub c := by
  apply (stubChart p κ).injective
  rw [Equiv.apply_symm_apply,stubChart_core]

@[ext] theorem OriginalAt.ext {Internal Label : Type*}
    {p : Label↪Internal} {κ : Label→Fin 3} {A B : OriginalAt p κ}
    (h : A.pairing=B.pairing) : A=B := by
  cases A
  cases B
  cases h
  rfl

instance {Internal Label : Type*} [Finite Internal] [Finite Label]
    {p : Label↪Internal} {κ : Label→Fin 3} : Finite (OriginalAt p κ) :=
  Finite.of_injective OriginalAt.pairing (fun _ _ h => OriginalAt.ext h)

namespace OriginalAt

variable {Internal Label : Type*} {p : Label↪Internal} {κ : Label→Fin 3}

theorem parent_mate (A : OriginalAt p κ) (i : Label) :
    A.pairing.mate (.inr (p i,κ i))=.inl i := by
  rw [← A.leaf_mate i]
  exact A.pairing.involutive (.inl i)

noncomputable def toRegular (A : OriginalAt p κ) : RegularSplice (StubCore p) Label where
  pairing := A.pairing.transport (stubChart p κ)
  pendant i := by
    change stubChart p κ
      (A.pairing.mate ((stubChart p κ).symm (.inr (i,2))))=.inr (i,3)
    rw [stubChart_symm_selected,A.parent_mate,stubChart_leaf]
  outer_core t := by
    obtain ⟨c,hc⟩ := A.outer_core t
    refine ⟨c,?_⟩
    change stubChart p κ
      (A.pairing.mate ((stubChart p κ).symm (outer t)))=.inl c
    rw [stubChart_symm_remaining,hc,stubChart_core]

noncomputable def fromRegular (p : Label↪Internal) (κ : Label→Fin 3)
    (R : RegularSplice (StubCore p) Label) : OriginalAt p κ where
  pairing := R.pairing.transport (stubChart p κ).symm
  leaf_mate i := by
    change (stubChart p κ).symm
      (R.pairing.mate (stubChart p κ (.inl i)))=.inr (p i,κ i)
    rw [stubChart_leaf,R.pendant_back,stubChart_symm_selected]
  outer_core t := by
    obtain ⟨c,hc⟩ := R.outer_core t
    refine ⟨c,?_⟩
    change (stubChart p κ).symm (R.pairing.mate
      (stubChart p κ (.inr (p t.1,remaining (κ t.1) t.2))))=coreStub c
    rw [stubChart_remaining,hc,stubChart_symm_core]

theorem from_to (A : OriginalAt p κ) : fromRegular p κ A.toRegular=A := by
  apply OriginalAt.ext
  exact A.pairing.transport_symm (stubChart p κ)

theorem to_from (R : RegularSplice (StubCore p) Label) :
    (fromRegular p κ R).toRegular=R := by
  apply RegularSplice.ext
  exact R.pairing.transport_symm_first (stubChart p κ)

noncomputable def regularEquiv (p : Label↪Internal) (κ : Label→Fin 3) :
    OriginalAt p κ ≃ RegularSplice (StubCore p) Label where
  toFun := toRegular
  invFun := fromRegular p κ
  left_inv := from_to
  right_inv := to_from

end OriginalAt

def OriginalData.forget {Internal Label : Type*} (D : OriginalData Internal Label) :
    Pairing (OriginalStubs Internal Label) := D.2.2.pairing

/-- The leaf mates determine both the parent injection and every selected
parent stub.  Thus an existential chart adds no multiplicity. -/
theorem OriginalData.forget_injective {Internal Label : Type*} :
    Function.Injective (@OriginalData.forget Internal Label) := by
  rintro ⟨p,κ,A⟩ ⟨q,η,B⟩ h
  change A.pairing=B.pairing at h
  have hs : ∀ i, (p i,κ i)=(q i,η i) := by
    intro i
    apply Sum.inr.inj
    calc
      Sum.inr (p i,κ i) = A.pairing.mate (.inl i) := (A.leaf_mate i).symm
      _ = B.pairing.mate (.inl i) := by rw [h]
      _ = .inr (q i,η i) := B.leaf_mate i
  have hp : p=q := by
    ext i
    exact congrArg Prod.fst (hs i)
  have hk : κ=η := by
    funext i
    exact congrArg Prod.snd (hs i)
  cases hp
  cases hk
  have hA : A=B := OriginalAt.ext h
  cases hA
  rfl

def OriginalData.toEvent {Internal Label : Type*} (D : OriginalData Internal Label) :
    {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} :=
  ⟨D.forget,D.1,D.2.1,D.2.2.leaf_mate,D.2.2.outer_core⟩

theorem OriginalData.toEvent_bijective {Internal Label : Type*} :
    Function.Bijective (@OriginalData.toEvent Internal Label) := by
  constructor
  · intro A B h
    exact OriginalData.forget_injective (congrArg Subtype.val h)
  · rintro ⟨P,p,κ,hL,hO⟩
    exact ⟨⟨p,κ,⟨P,hL,hO⟩⟩,rfl⟩

noncomputable def originalEventDataEquiv (Internal Label : Type*) :
    {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
      OriginalData Internal Label :=
  (Equiv.ofBijective OriginalData.toEvent OriginalData.toEvent_bijective).symm

/-- The exact configuration-model decomposition, starting from the
original stubs rather than assuming a pre-existing splice chart. -/
noncomputable def originalPairingEquiv (Internal Label : Type*) :
    {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
      Σ p : Label↪Internal, Σ κ : Label→Fin 3, MarkedPairing (StubCore p) Label :=
  (originalEventDataEquiv Internal Label).trans
    (Equiv.sigmaCongrRight (fun p =>
      Equiv.sigmaCongrRight (fun κ =>
        (OriginalAt.regularEquiv p κ).trans (regularSpliceEquiv (StubCore p) Label))))

theorem original_pairing_bijection (Internal Label : Type*) :
    Nonempty
      ({P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
        Σ p : Label↪Internal, Σ κ : Label→Fin 3, MarkedPairing (StubCore p) Label) :=
  ⟨originalPairingEquiv Internal Label⟩

theorem freeVertex_card {Internal Label : Type*} [Fintype Internal] [Fintype Label]
    (p : Label↪Internal) : Nat.card (FreeVertex p)=Nat.card Internal-Nat.card Label := by
  classical
  have h := Fintype.card_congr (vertexChart p)
  rw [Fintype.card_sum] at h
  simp only [Nat.card_eq_fintype_card]
  omega

theorem stubCore_card {Internal Label : Type*} [Fintype Internal] [Fintype Label]
    (p : Label↪Internal) :
    Nat.card (StubCore p)=3*(Nat.card Internal-Nat.card Label) := by
  classical
  rw [Nat.card_prod]
  change Nat.card (FreeVertex p)*Nat.card (Fin 3)=_
  rw [freeVertex_card,Nat.card_fin]
  omega

end TwoCard
