import Mathlib

/-! Exact cardinalities for the actual unordered sequence-pair queries used in
the guarded vertex-cover construction.  Queries outside the construction are
allowed in every lower bound. -/
namespace PairCertificates

universe u

inductive DesignRow (V : Type u) where
  | vertex : V → DesignRow V
  | backbone : DesignRow V
  | connector : ℕ → DesignRow V
  deriving DecidableEq

abbrev DesignQuery (V : Type u) := Finset (DesignRow V)

variable {V : Type u} [DecidableEq V]

def baseQuery (e : Finset V) : DesignQuery V := e.image DesignRow.vertex

def baseQueries (E : Finset (Finset V)) : Finset (DesignQuery V) :=
  E.image baseQuery

def spoke (v : V) : DesignQuery V := {DesignRow.backbone, DesignRow.vertex v}

def spokes (C : Finset V) : Finset (DesignQuery V) := C.image spoke

def Covers (E : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ e ∈ E, ∃ v ∈ e, v ∈ C

def GuardFamily (F : Finset (DesignQuery V)) : Prop :=
  ∀ q ∈ F, ∃ i : ℕ, DesignRow.connector i ∈ q

def FeasibleDesign (E : Finset (Finset V)) (F Q : Finset (DesignQuery V)) : Prop :=
  baseQueries E ⊆ Q ∧ F ⊆ Q ∧ ∀ e ∈ E, ∃ v ∈ e, spoke v ∈ Q

def canonicalQueries (E : Finset (Finset V)) (F : Finset (DesignQuery V))
    (C : Finset V) : Finset (DesignQuery V) :=
  (baseQueries E ∪ F) ∪ spokes C

def coverOf [Fintype V] (Q : Finset (DesignQuery V)) : Finset V :=
  Finset.univ.filter (fun v => spoke v ∈ Q)

theorem baseQuery_injective : Function.Injective (baseQuery (V := V)) := by
  apply Finset.image_injective
  intro v w h
  cases h
  rfl

theorem spoke_injective : Function.Injective (spoke (V := V)) := by
  intro v w h
  have hv : DesignRow.vertex v ∈ spoke w := by
    rw [← h]
    simp [spoke]
  simpa [spoke] using hv

@[simp] theorem card_baseQueries (E : Finset (Finset V)) :
    (baseQueries E).card = E.card := by
  exact Finset.card_image_of_injective E baseQuery_injective

@[simp] theorem card_spokes (C : Finset V) : (spokes C).card = C.card := by
  exact Finset.card_image_of_injective C spoke_injective

@[simp] theorem backbone_not_mem_baseQuery (e : Finset V) :
    DesignRow.backbone ∉ baseQuery e := by
  simp [baseQuery]

@[simp] theorem connector_not_mem_baseQuery (e : Finset V) (i : ℕ) :
    DesignRow.connector i ∉ baseQuery e := by
  simp [baseQuery]

@[simp] theorem connector_not_mem_spoke (v : V) (i : ℕ) :
    DesignRow.connector i ∉ spoke v := by
  simp [spoke]

theorem baseQueries_disjoint_spokes (E : Finset (Finset V)) (C : Finset V) :
    Disjoint (baseQueries E) (spokes C) := by
  apply Finset.disjoint_left.mpr
  intro q hq hs
  rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
  rcases Finset.mem_image.mp hs with ⟨v, hv, hsp⟩
  have hb : DesignRow.backbone ∈ baseQuery e := by
    rw [← hsp]
    simp [spoke]
  exact backbone_not_mem_baseQuery e hb

theorem baseQueries_disjoint_guards (E : Finset (Finset V))
    {F : Finset (DesignQuery V)} (hF : GuardFamily F) :
    Disjoint (baseQueries E) F := by
  apply Finset.disjoint_left.mpr
  intro q hq hf
  rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
  rcases hF _ hf with ⟨i, hi⟩
  exact connector_not_mem_baseQuery e i hi

theorem guards_disjoint_spokes {F : Finset (DesignQuery V)}
    (hF : GuardFamily F) (C : Finset V) : Disjoint F (spokes C) := by
  apply Finset.disjoint_left.mpr
  intro q hf hs
  rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
  rcases hF _ hf with ⟨i, hi⟩
  exact connector_not_mem_spoke v i hi

theorem card_canonicalQueries (E : Finset (Finset V))
    {F : Finset (DesignQuery V)} (hF : GuardFamily F) (C : Finset V) :
    (canonicalQueries E F C).card = E.card + F.card + C.card := by
  have h₁ := baseQueries_disjoint_guards E hF
  have h₂ : Disjoint (baseQueries E ∪ F) (spokes C) := by
    apply Finset.disjoint_left.mpr
    intro q hq hs
    rcases Finset.mem_union.mp hq with hb | hf
    · exact Finset.disjoint_left.mp (baseQueries_disjoint_spokes E C) hb hs
    · exact Finset.disjoint_left.mp (guards_disjoint_spokes hF C) hf hs
  unfold canonicalQueries
  rw [Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁,
    card_baseQueries, card_spokes]

@[simp] theorem mem_coverOf [Fintype V] (Q : Finset (DesignQuery V)) (v : V) :
    v ∈ coverOf Q ↔ spoke v ∈ Q := by
  simp [coverOf]

theorem projection_is_cover [Fintype V] {E : Finset (Finset V)}
    {F Q : Finset (DesignQuery V)} (hQ : FeasibleDesign E F Q) :
    Covers E (coverOf Q) := by
  intro e he
  rcases hQ.2.2 e he with ⟨v, hv, hsp⟩
  exact ⟨v, hv, (mem_coverOf Q v).mpr hsp⟩

theorem spokes_coverOf_subset [Fintype V] (Q : Finset (DesignQuery V)) :
    spokes (coverOf Q) ⊆ Q := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
  exact (mem_coverOf Q v).mp hv

theorem canonical_projection_subset [Fintype V] {E : Finset (Finset V)}
    {F Q : Finset (DesignQuery V)} (hQ : FeasibleDesign E F Q) :
    canonicalQueries E F (coverOf Q) ⊆ Q := by
  intro q hq
  rcases Finset.mem_union.mp hq with hleft | hsp
  · rcases Finset.mem_union.mp hleft with hb | hf
    · exact hQ.1 hb
    · exact hQ.2.1 hf
  · exact spokes_coverOf_subset Q hsp

theorem query_card_lower [Fintype V] {E : Finset (Finset V)}
    {F Q : Finset (DesignQuery V)} (hF : GuardFamily F)
    (hQ : FeasibleDesign E F Q) :
    E.card + F.card + (coverOf Q).card ≤ Q.card := by
  calc
    E.card + F.card + (coverOf Q).card =
        (canonicalQueries E F (coverOf Q)).card :=
      (card_canonicalQueries E hF (coverOf Q)).symm
    _ ≤ Q.card := Finset.card_le_card (canonical_projection_subset hQ)

theorem canonical_feasible {E : Finset (Finset V)}
    (F : Finset (DesignQuery V)) {C : Finset V} (hC : Covers E C) :
    FeasibleDesign E F (canonicalQueries E F C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  · intro q hq
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  · intro e he
    rcases hC e he with ⟨v, hv, hc⟩
    refine ⟨v, hv, ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hc, rfl⟩)

theorem design_budget_iff [Fintype V] (E : Finset (Finset V))
    {F : Finset (DesignQuery V)} (hF : GuardFamily F) (k : ℕ) :
    (∃ Q, FeasibleDesign E F Q ∧ Q.card ≤ E.card + F.card + k) ↔
      ∃ C, Covers E C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨Q, hQ, hbound⟩
    refine ⟨coverOf Q, projection_is_cover hQ, ?_⟩
    have hlower := query_card_lower hF hQ
    omega
  · rintro ⟨C, hC, hbound⟩
    refine ⟨canonicalQueries E F C, canonical_feasible F hC, ?_⟩
    rw [card_canonicalQueries E hF C]
    omega

theorem canonical_optimal [Fintype V] {E : Finset (Finset V)}
    {F : Finset (DesignQuery V)} (hF : GuardFamily F) (C : Finset V)
    (hmin : ∀ D, Covers E D → C.card ≤ D.card)
    {Q : Finset (DesignQuery V)} (hQ : FeasibleDesign E F Q) :
    (canonicalQueries E F C).card ≤ Q.card := by
  rw [card_canonicalQueries E hF C]
  have hc := hmin (coverOf Q) (projection_is_cover hQ)
  have hq := query_card_lower hF hQ
  omega

def leftGuard (p : ℕ → DesignRow V) (i : ℕ) : DesignQuery V :=
  {p i, DesignRow.connector i}

def rightGuard (p : ℕ → DesignRow V) (i : ℕ) : DesignQuery V :=
  {DesignRow.connector i, p (i + 1)}

def guardQueries (p : ℕ → DesignRow V) (k : ℕ) : Finset (DesignQuery V) :=
  (Finset.range (k - 1)).image (leftGuard p) ∪
    (Finset.range (k - 1)).image (rightGuard p)

theorem leftGuard_injective {p : ℕ → DesignRow V}
    (hp : ∀ i j, p i ≠ DesignRow.connector j) :
    Function.Injective (leftGuard p) := by
  intro i j he
  have hm : DesignRow.connector i ∈ leftGuard p j := by
    rw [← he]
    simp [leftGuard]
  simp only [leftGuard, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact False.elim (hp j i h.symm)
  · simpa using h

theorem rightGuard_injective {p : ℕ → DesignRow V}
    (hp : ∀ i j, p i ≠ DesignRow.connector j) :
    Function.Injective (rightGuard p) := by
  intro i j he
  have hm : DesignRow.connector i ∈ rightGuard p j := by
    rw [← he]
    simp [rightGuard]
  simp only [rightGuard, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · simpa using h
  · exact False.elim (hp (j + 1) i h.symm)

theorem guardQueries_isGuardFamily (p : ℕ → DesignRow V) (k : ℕ) :
    GuardFamily (guardQueries p k) := by
  intro q hq
  rcases Finset.mem_union.mp hq with hl | hr
  · rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
    exact ⟨i, by simp [leftGuard]⟩
  · rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    exact ⟨i, by simp [rightGuard]⟩

theorem card_guardQueries {p : ℕ → DesignRow V} (k : ℕ)
    (hp : ∀ i j, p i ≠ DesignRow.connector j)
    (hsep : ∀ i, i < k - 1 → p i ≠ p (i + 1)) :
    (guardQueries p k).card = 2 * (k - 1) := by
  have hd : Disjoint ((Finset.range (k - 1)).image (leftGuard p))
      ((Finset.range (k - 1)).image (rightGuard p)) := by
    apply Finset.disjoint_left.mpr
    intro q hl hr
    rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨j, hj, he⟩
    have hm : DesignRow.connector i ∈ rightGuard p j := by
      rw [he]
      simp [leftGuard]
    simp only [rightGuard, Finset.mem_insert, Finset.mem_singleton] at hm
    have hij : i = j := by
      rcases hm with h | h
      · simpa using h
      · exact False.elim (hp (j + 1) i h.symm)
    subst j
    have hm : p i ∈ rightGuard p i := by
      rw [he]
      simp [leftGuard]
    simp only [rightGuard, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hp i i h
    · exact hsep i (Finset.mem_range.mp hi) h
  unfold guardQueries
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (leftGuard_injective hp),
    Finset.card_image_of_injective _ (rightGuard_injective hp)]
  simp only [Finset.card_range]
  omega

end PairCertificates
