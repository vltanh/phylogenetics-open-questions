import TwoCard.Pairing

/-! Edge coordinates for a pairing give a marking bijection and constant
fibre sizes for disjoint oriented marked edges. -/

namespace TwoCard

-- BEGIN PAIRING COUNT SHARED DEFINITIONS
def EdgeRepresentative {Core : Type*} [LinearOrder Core] (Q : Pairing Core) :=
  {c : Core // c<Q.mate c}

def FixedMarks {Core : Type*} (Q : Pairing Core) (Label : Type*) :=
  {ends : (Label×Bool) ↪ Core //
    ∀ i, Q.mate (ends (i,false))=ends (i,true)}
-- END PAIRING COUNT SHARED DEFINITIONS

section Coordinates

variable {Core : Type*} [LinearOrder Core] (Q : Pairing Core)

theorem reverse_less (c : Core) (h : ¬c<Q.mate c) : Q.mate c<c :=
  lt_of_le_of_ne (le_of_not_gt h) (Q.noFixed c)

def edgeEndpoint (e : EdgeRepresentative Q) (b : Bool) : Core :=
  if b then Q.mate e.1 else e.1

@[simp] theorem mate_edgeEndpoint (e : EdgeRepresentative Q) (b : Bool) :
    Q.mate (edgeEndpoint Q e b)=edgeEndpoint Q e (!b) := by
  cases b <;> simp [edgeEndpoint,Q.involutive _]

/-- Every actual paired stub is a canonical edge representative and one bit. -/
noncomputable def pairingCoordinates : Core ≃ EdgeRepresentative Q × Bool where
  toFun c := if h : c<Q.mate c then (⟨c,h⟩,false)
    else (⟨Q.mate c,by simpa only [Q.involutive _] using reverse_less Q c h⟩,true)
  invFun p := edgeEndpoint Q p.1 p.2
  left_inv c := by
    by_cases h : c<Q.mate c
    · simp [h,edgeEndpoint]
    · simp [h,edgeEndpoint,Q.involutive _]
  right_inv p := by
    rcases p with ⟨e,b⟩
    cases b
    · simp [edgeEndpoint,e.2] <;> rfl
    · simp [edgeEndpoint,Q.involutive _,not_lt_of_ge e.2.le]; rfl

@[simp] theorem coordinates_endpoint (e : EdgeRepresentative Q) (b : Bool) :
    pairingCoordinates Q (edgeEndpoint Q e b)=(e,b) :=
  (pairingCoordinates Q).apply_symm_apply (e,b)

theorem endpoint_injective :
    Function.Injective (fun p : EdgeRepresentative Q×Bool => edgeEndpoint Q p.1 p.2) :=
  (pairingCoordinates Q).symm.injective

theorem coordinates_mate (c : Core) :
    pairingCoordinates Q (Q.mate c)=
      ((pairingCoordinates Q c).1,!(pairingCoordinates Q c).2) := by
  have hc : edgeEndpoint Q (pairingCoordinates Q c).1 (pairingCoordinates Q c).2=c :=
    (pairingCoordinates Q).symm_apply_apply c
  calc
    pairingCoordinates Q (Q.mate c)=
        pairingCoordinates Q (Q.mate
          (edgeEndpoint Q (pairingCoordinates Q c).1 (pairingCoordinates Q c).2)) := by rw [hc]
    _ = pairingCoordinates Q
        (edgeEndpoint Q (pairingCoordinates Q c).1 (!(pairingCoordinates Q c).2)) := by
      rw [mate_edgeEndpoint]
    _ = _ := coordinates_endpoint Q _ _

theorem same_representative {c d : Core}
    (h : (pairingCoordinates Q c).1=(pairingCoordinates Q d).1) :
    c=d ∨ c=Q.mate d := by
  by_cases hb : (pairingCoordinates Q c).2=(pairingCoordinates Q d).2
  · left
    exact (pairingCoordinates Q).injective (Prod.ext h hb)
  · right
    apply (pairingCoordinates Q).injective
    rw [coordinates_mate]
    refine Prod.ext h ?_
    cases hc : (pairingCoordinates Q c).2 <;>
      cases hd : (pairingCoordinates Q d).2 <;> simp_all

end Coordinates

section Markings

variable {Core Label : Type*} [LinearOrder Core] (Q : Pairing Core)

noncomputable def markedRepresentatives (M : FixedMarks Q Label) : Label ↪ EdgeRepresentative Q where
  toFun i := (pairingCoordinates Q (M.1 (i,false))).1
  inj' := by
    intro i j h
    rcases same_representative Q h with he | he
    · exact congrArg Prod.fst (M.1.injective he)
    · rw [M.2 j] at he
      have hh := congrArg Prod.snd (M.1.injective he)
      cases hh

noncomputable def markedOrientation (M : FixedMarks Q Label) : Label → Bool :=
  fun i => (pairingCoordinates Q (M.1 (i,false))).2

private def toggle (a b : Bool) : Bool := if b then !a else a

private theorem toggle_injective (a : Bool) : Function.Injective (toggle a) := by
  intro b c h
  cases a <;> cases b <;> cases c <;> simp_all [toggle]

noncomputable def markingFromCoordinates
    (r : Label ↪ EdgeRepresentative Q) (b : Label → Bool) : FixedMarks Q Label := by
  refine ⟨⟨fun t => edgeEndpoint Q (r t.1) (toggle (b t.1) t.2),?_⟩,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ h
    have he : (r i, toggle (b i) s) = (r j, toggle (b j) t) := endpoint_injective Q h
    have hij := r.injective (congrArg Prod.fst he)
    subst j
    have hst := toggle_injective (b i) (congrArg Prod.snd he)
    subst t
    rfl
  · intro i
    change Q.mate (edgeEndpoint Q (r i) (toggle (b i) false))=
      edgeEndpoint Q (r i) (toggle (b i) true)
    simp [toggle,mate_edgeEndpoint]

theorem marking_coordinates_inverse (M : FixedMarks Q Label) :
    markingFromCoordinates Q (markedRepresentatives Q M) (markedOrientation Q M)=M := by
  apply Subtype.ext
  apply DFunLike.ext
  rintro ⟨i,b⟩
  have h0 : (markingFromCoordinates Q (markedRepresentatives Q M)
      (markedOrientation Q M)).1 (i,false)=M.1 (i,false) := by
    change edgeEndpoint Q (pairingCoordinates Q (M.1 (i,false))).1
      (pairingCoordinates Q (M.1 (i,false))).2=M.1 (i,false)
    exact (pairingCoordinates Q).symm_apply_apply _
  cases b
  · exact h0
  · rw [← (markingFromCoordinates Q (markedRepresentatives Q M)
      (markedOrientation Q M)).2 i,h0,M.2 i]

theorem coordinates_marking_inverse
    (r : Label ↪ EdgeRepresentative Q) (b : Label → Bool) :
    (markedRepresentatives Q (markingFromCoordinates Q r b),
      markedOrientation Q (markingFromCoordinates Q r b))=(r,b) := by
  apply Prod.ext
  · apply DFunLike.ext
    intro i
    change (pairingCoordinates Q (edgeEndpoint Q (r i) (b i))).1=r i
    rw [coordinates_endpoint]
  · funext i
    change (pairingCoordinates Q (edgeEndpoint Q (r i) (b i))).2=b i
    rw [coordinates_endpoint]

/-- An explicit bijection: choose distinct edges, then independently orient
each chosen edge. No cardinality equality is built into the data. -/
noncomputable def markedEdgeEquiv :
    FixedMarks Q Label ≃ (Label ↪ EdgeRepresentative Q) × (Label → Bool) where
  toFun M := (markedRepresentatives Q M,markedOrientation Q M)
  invFun p := markingFromCoordinates Q p.1 p.2
  left_inv := marking_coordinates_inverse Q
  right_inv p := coordinates_marking_inverse Q p.1 p.2

end Markings

noncomputable def markedPairingSigmaEquiv (Core Label : Type*) :
    MarkedPairing Core Label ≃ Σ Q : Pairing Core, FixedMarks Q Label where
  toFun M := ⟨M.pairing,⟨M.ends,M.paired⟩⟩
  invFun M := ⟨M.1,M.2.1,M.2.2⟩
  left_inv M := by cases M; rfl
  right_inv M := by rcases M with ⟨Q,E,h⟩; rfl

noncomputable instance {Core : Type*} [LinearOrder Core] [Fintype Core]
    (Q : Pairing Core) : Fintype (EdgeRepresentative Q) := by
  unfold EdgeRepresentative
  infer_instance

instance {Core Label : Type*} [Finite Core] [Finite Label] (Q : Pairing Core) :
    Finite (FixedMarks Q Label) := by
  unfold FixedMarks
  infer_instance

section Counting

variable {Core Label : Type*} [LinearOrder Core] [Fintype Core] [Fintype Label]

theorem edge_representative_card (Q : Pairing Core) :
    Nat.card (EdgeRepresentative Q)=Nat.card Core/2 := by
  classical
  have hc := Fintype.card_congr (pairingCoordinates Q)
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  simp only [Nat.card_eq_fintype_card]
  omega

theorem marked_edge_count (Q : Pairing Core) :
    Nat.card (FixedMarks Q Label)=
      (Nat.card Core/2).descFactorial (Nat.card Label)*2^(Nat.card Label) := by
  classical
  letI : Fintype (FixedMarks Q Label) := Fintype.ofFinite _
  have hc := Fintype.card_congr (markedEdgeEquiv (Label:=Label) Q)
  simp only [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,
    Fintype.card_bool] at hc
  have he := edge_representative_card Q
  simp only [Nat.card_eq_fintype_card] at he ⊢
  rw [he] at hc
  exact hc

/-- The conditional marking fibre is exactly constant across core pairings. -/
theorem marking_fibres_equal (P Q : Pairing Core) :
    Nat.card (FixedMarks P Label)=Nat.card (FixedMarks Q Label) := by
  rw [marked_edge_count,marked_edge_count]

end Counting

/-- Independent choices of distinct leaf parents and their leaf-adjacent
stub have precisely the factor appearing in the configuration count. -/
theorem parent_stub_choices_card (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] :
    Nat.card ((Label ↪ Internal) × (Label → Fin 3))=
      (Nat.card Internal).descFactorial (Nat.card Label)*3^(Nat.card Label) := by
  classical
  simp [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_embedding_eq,
    Fintype.card_fin]

end TwoCard
