import Mathlib

/-! Independent canonical model with only definition-construction helpers. -/
namespace ConsistentScan
open scoped BigOperators Classical
noncomputable section

section


def prefixSum {n : ℕ} (f : Fin n → ℕ) (t : ℕ) : ℕ :=
  ∑ i, if i.val < t then f i else 0

theorem prefix_zero {n : ℕ} (f : Fin n → ℕ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

theorem prefix_full {n : ℕ} (f : Fin n → ℕ) : prefixSum f n = ∑ i, f i := by
  simp [prefixSum]

theorem prefix_mono {n : ℕ} (f : Fin n → ℕ) {t u : ℕ} (htu : t ≤ u) :
    prefixSum f t ≤ prefixSum f u := by
  apply Finset.sum_le_sum
  intro i _
  by_cases ht : i.val < t
  · have hu : i.val < u := lt_of_lt_of_le ht htu
    simp [ht, hu]
  · simp only [if_neg ht]
    exact Nat.zero_le _

theorem prefix_le_total {n : ℕ} (f : Fin n → ℕ) (t : ℕ) :
    prefixSum f t ≤ ∑ i, f i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem prefix_step {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    prefixSum f (j.val + 1) = prefixSum f j.val + f j := by
  unfold prefixSum
  calc
    _ = ∑ i : Fin n,
        ((if i.val < j.val then f i else 0) + (if i = j then f i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i = j
      · subst i
        simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hl : i.val < j.val
        · have hs : i.val < j.val + 1 := by omega
          simp [hl, hs, hij]
        · have hs : ¬ i.val < j.val + 1 := by omega
          simp [hl, hs, hij]
    _ = _ := by simp [Finset.sum_add_distrib]

abbrev RowPlacement (b slack : ℕ) := Sym (Fin (b + 1)) slack

def gapCount {b slack : ℕ} (g : RowPlacement b slack) (j : Fin (b + 1)) : ℕ :=
  (g : Multiset (Fin (b + 1))).count j

theorem gapCount_total {b slack : ℕ} (g : RowPlacement b slack) :
    (∑ j, gapCount g j) = slack := by
  have h : (∑ j : Fin (b + 1), (g : Multiset (Fin (b + 1))).count j) =
      (g : Multiset (Fin (b + 1))).card :=
    Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
  exact h.trans g.property

def ofGapCounts {b slack : ℕ} (f : Fin (b + 1) → ℕ)
    (hf : (∑ j, f j) = slack) : RowPlacement b slack :=
  ⟨∑ j, Multiset.replicate (f j) j, by simpa using hf⟩

def occupied {b : ℕ} (ℓ : Fin b → ℕ) : ℕ := ∑ j, ℓ j

def blockStart {b slack : ℕ} (ℓ : Fin b → ℕ) (g : RowPlacement b slack)
    (j : Fin b) : ℕ := prefixSum ℓ j.val + prefixSum (gapCount g) (j.val + 1)

def sitePosition {b slack : ℕ} (ℓ : Fin b → ℕ) (g : RowPlacement b slack)
    (s : Σ j : Fin b, Fin (ℓ j)) : ℕ := blockStart ℓ g s.1 + s.2.val

theorem sitePosition_lt {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (s : Σ j : Fin b, Fin (ℓ j)) :
    sitePosition ℓ g s < occupied ℓ + slack := by
  have hlen := prefix_le_total ℓ (s.1.val + 1)
  rw [prefix_step] at hlen
  have hgap := prefix_le_total (gapCount g) (s.1.val + 1)
  rw [gapCount_total] at hgap
  have ht := s.2.is_lt
  dsimp [sitePosition, blockStart, occupied] at *
  omega

theorem sitePosition_block_order {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (s t : Σ j : Fin b, Fin (ℓ j))
    (hst : s.1 < t.1) : sitePosition ℓ g s < sitePosition ℓ g t := by
  have hidx : s.1.val + 1 ≤ t.1.val := by exact hst
  have hlen := prefix_mono ℓ hidx
  rw [prefix_step] at hlen
  have hgap := prefix_mono (gapCount g)
    (show s.1.val + 1 ≤ t.1.val + 1 by omega)
  have hs := s.2.is_lt
  dsimp [sitePosition, blockStart]
  omega

theorem sitePosition_injective {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) : Function.Injective (sitePosition ℓ g) := by
  rintro ⟨j, t⟩ ⟨k, u⟩ h
  rcases lt_trichotomy j k with hjk | hjk | hkj
  · have hh := sitePosition_block_order ℓ g ⟨j, t⟩ ⟨k, u⟩ hjk
    omega
  · subst k
    have htu : t = u := by
      apply Fin.ext
      dsimp [sitePosition] at h
      omega
    subst u
    rfl
  · have hh := sitePosition_block_order ℓ g ⟨k, u⟩ ⟨j, t⟩ hkj
    omega

def rowEmbedding {b slack : ℕ} (ℓ : Fin b → ℕ) (g : RowPlacement b slack) :
    (Σ j : Fin b, Fin (ℓ j)) ↪ Fin (occupied ℓ + slack) where
  toFun s := ⟨sitePosition ℓ g s, sitePosition_lt ℓ g s⟩
  inj' := fun _ _ h => sitePosition_injective ℓ g (congrArg Fin.val h)

theorem rowEmbedding_offset {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (j : Fin b) (t : Fin (ℓ j)) :
    (rowEmbedding ℓ g ⟨j, t⟩).val = blockStart ℓ g j + t.val := rfl

theorem rowEmbedding_consecutive {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (j : Fin b) (t u : Fin (ℓ j))
    (htu : u.val = t.val + 1) :
    (rowEmbedding ℓ g ⟨j, u⟩).val = (rowEmbedding ℓ g ⟨j, t⟩).val + 1 := by
  simp only [rowEmbedding_offset, htu]
  omega

theorem rowEmbedding_block_order {b slack : ℕ} (ℓ : Fin b → ℕ)
    (g : RowPlacement b slack) (s t : Σ j : Fin b, Fin (ℓ j))
    (hst : s.1 < t.1) : rowEmbedding ℓ g s < rowEmbedding ℓ g t :=
  sitePosition_block_order ℓ g s t hst

end

section
variable {K : Type*} [CommSemiring K]

end

section
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
variable {S : Type*} [Fintype S] {E : S → Type*}
    [∀ s, Fintype (E s)] [∀ s, Nonempty (E s)]

noncomputable def eventMass (w : Ω → ℚ) (P : Ω → Prop) : ℚ := by
  classical
  exact ∑ x, if P x then w x else 0

noncomputable def tail (w : Ω → ℚ) (score : Ω → ℤ) (t : ℤ) : ℚ :=
  eventMass w (fun x => t ≤ score x)

end

section
variable {Ω C : Type*} [Fintype Ω] [Fintype C]

noncomputable def scorePGF (w : Ω → ℚ) (score : Ω → ℕ) : Polynomial ℚ :=
  ∑ x, Polynomial.monomial (score x) (w x)

def convolution (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

end

section
variable {V E C A : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype A]

abbrev ColumnSite (col : V → C) (c : C) := {v : V // col v = c}

abbrev ColumnEdge (col : V → C) (left : E → V) (c : C) :=
  {e : E // col (left e) = c}

def graphScore (left right : E → V) (σ : A → A → ℕ) (x : V → A) : ℕ :=
  ∑ e, σ (x (left e)) (x (right e))

def localColumnScore (col : V → C) (left right : E → V)
    (hc : ∀ e, col (left e) = col (right e)) (σ : A → A → ℕ)
    (c : C) (x : ColumnSite col c → A) : ℕ :=
  ∑ e : ColumnEdge col left c,
    σ (x ⟨left e.val, e.property⟩)
      (x ⟨right e.val, (hc e.val).symm.trans e.property⟩)

def splitLabels (col : V → C) :
    (V → A) ≃ ((c : C) → ColumnSite col c → A) :=
  (Equiv.arrowCongr (Equiv.sigmaFiberEquiv col).symm (Equiv.refl A)).trans
    (Equiv.piCurry (fun (c : C) (_ : ColumnSite col c) => A))

end

section


structure Layout (R : Type*) where
  blocks : R → ℕ
  length : (r : R) → Fin (blocks r) → ℕ
  slack : R → ℕ
  positive : ∀ r j, 0 < length r j

abbrev Site {R : Type*} (L : Layout R) := Σ r : R, Σ j : Fin (L.blocks r), Fin (L.length r j)

abbrev InputSite {R : Type*} (L : Layout R) := Σ r : R, Fin (occupied (L.length r) + L.slack r)

abbrev Placement {R : Type*} (L : Layout R) := (r : R) → RowPlacement (L.blocks r) (L.slack r)

def place {R : Type*} (L : Layout R) (g : Placement L) : Site L ↪ InputSite L where
  toFun s := ⟨s.1, rowEmbedding (L.length s.1) (g s.1) s.2⟩
  inj' := by
    rintro ⟨r, s⟩ ⟨r', t⟩ h
    have hr : r = r' := congrArg Sigma.fst h
    subst r'
    have ht : rowEmbedding (L.length r) (g r) s =
        rowEmbedding (L.length r) (g r) t := by simpa using h
    have hs := (rowEmbedding (L.length r) (g r)).injective ht
    subst t
    rfl

structure Fragment {R : Type*} (L : Layout R) where
  leftRow : R
  rightRow : R
  different : leftRow ≠ rightRow
  leftBlock : Fin (L.blocks leftRow)
  rightBlock : Fin (L.blocks rightRow)
  leftStart : ℕ
  rightStart : ℕ
  size : ℕ
  positive : 0 < size
  leftBound : leftStart + size ≤ L.length leftRow leftBlock
  rightBound : rightStart + size ≤ L.length rightRow rightBlock

def Fragment.leftSite {R : Type*} {L : Layout R} (f : Fragment L) (t : Fin f.size) : Site L :=
  ⟨f.leftRow, f.leftBlock, ⟨f.leftStart + t.val, by have := t.is_lt; have := f.leftBound; omega⟩⟩

def Fragment.rightSite {R : Type*} {L : Layout R} (f : Fragment L) (t : Fin f.size) : Site L :=
  ⟨f.rightRow, f.rightBlock, ⟨f.rightStart + t.val, by have := t.is_lt; have := f.rightBound; omega⟩⟩

def fragmentEdges {R : Type*} {L : Layout R} (fs : List (Fragment L)) :
    Finset (Site L × Site L) := by
  classical
  exact fs.toFinset.biUnion (fun f =>
    Finset.univ.image (fun t : Fin f.size => (f.leftSite t, f.rightSite t)))

structure Consistency {R : Type*} {L : Layout R} (fs : List (Fragment L)) where
  columns : ℕ
  col : Site L → Fin columns
  rowOrder : ∀ r (s t : Σ j : Fin (L.blocks r), Fin (L.length r j)),
    (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.val < t.2.val)) → col ⟨r, s⟩ < col ⟨r, t⟩
  aligned : ∀ f ∈ fs, ∀ t : Fin f.size, col (f.leftSite t) = col (f.rightSite t)

theorem consistency_edges {R : Type*} {L : Layout R}
    (fs : List (Fragment L)) (H : Consistency fs)
    (e : {e // e ∈ fragmentEdges fs}) : H.col e.val.1 = H.col e.val.2 := by
  classical
  obtain ⟨f, hf, he⟩ := Finset.mem_biUnion.mp e.property
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp he
  have ha := H.aligned f (List.mem_toFinset.mp hf) t
  simpa only [← ht] using ha

def sourceScore {R A : Type*} {L : Layout R} (fs : List (Fragment L))
    (σ : A → A → ℤ) (x : Site L → A) : ℤ :=
  ∑ e ∈ fragmentEdges fs, σ (x e.1) (x e.2)

def inputMass {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (x : InputSite L → A) : ℚ :=
  ∏ u, p u.1 (x u)

def shapeMass {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (x : Site L → A) : ℚ :=
  ∏ v, p v.1 (x v)

def sourceNatScore {R A : Type*} {L : Layout R} (fs : List (Fragment L))
    (σ : A → A → ℕ) (x : Site L → A) : ℕ :=
  ∑ e ∈ fragmentEdges fs, σ (x e.1) (x e.2)

end

section


abbrev singletonLayout (n : ℕ) : Layout (Fin n) where
  blocks := fun _ => 1
  length := fun _ _ => 1
  slack := fun _ => 0
  positive := by intros; decide

def singletonSite {n : ℕ} (v : Fin n) : Site (singletonLayout n) := ⟨v, 0, 0⟩

def singletonSites (n : ℕ) : Fin n ≃ Site (singletonLayout n) where
  toFun := singletonSite
  invFun := Sigma.fst
  left_inv := by intro v; rfl
  right_inv := by
    rintro ⟨v, j, k⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl

abbrev singletonFragment {n : ℕ} (e : Fin n × Fin n) (hne : e.1 ≠ e.2) :
    Fragment (singletonLayout n) where
  leftRow := e.1
  rightRow := e.2
  different := hne
  leftBlock := 0
  rightBlock := 0
  leftStart := 0
  rightStart := 0
  size := 1
  positive := by decide
  leftBound := by change 1 ≤ 1; exact le_rfl
  rightBound := by change 1 ≤ 1; exact le_rfl

def singletonFragments {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) : List (Fragment (singletonLayout n)) :=
  E.attach.toList.map (fun e => singletonFragment e.val (hne e.val e.property))

def singletonConsistency {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) : Consistency (singletonFragments E hne) where
  columns := 1
  col := fun _ => 0
  rowOrder := by
    intro r s t h
    have hj : s.1 = t.1 := Subsingleton.elim _ _
    have hs : s.2.val = 0 := by have := s.2.is_lt; change s.2.val < 1 at this; omega
    have ht : t.2.val = 0 := by have := t.2.is_lt; change t.2.val < 1 at this; omega
    rcases h with h | ⟨_, h⟩
    · exact False.elim ((ne_of_lt h) hj)
    · omega
  aligned := by intros; rfl

def fourMatch (a b : Fin 4) : ℕ := if a = b then 1 else 0

def monochromatic {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → Fin 4) : ℕ :=
  ∑ e ∈ E, fourMatch (x e.1) (x e.2)

def singletonAssignments (n : ℕ) :
    (Fin n → Fin 4) ≃ (Site (singletonLayout n) → Fin 4) where
  toFun x s := x s.1
  invFun y v := y (singletonSite v)
  left_inv := by intro x; rfl
  right_inv := by
    intro y
    funext s
    rcases s with ⟨v, j, k⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl

def singletonTail {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (t : ℕ) : ℚ :=
  tail (shapeMass (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)))
    (fun x => (sourceNatScore (singletonFragments E hne) fourMatch x : ℤ)) (t : ℤ)

set_option maxHeartbeats 2000000 in

end

section


abbrev SequenceSite {R : Type*} (n : R → ℕ) := Σ r : R, Fin (n r)

def sequenceMass {R A : Type*} [Fintype R] [Fintype A]
    (n : R → ℕ) (p : R → A → ℚ) (x : SequenceSite n → A) : ℚ :=
  ∏ u, p u.1 (x u)

def placeInto {R : Type*} (L : Layout R) (n : R → ℕ)
    (hlen : ∀ r, occupied (L.length r) + L.slack r = n r)
    (g : Placement L) : Site L ↪ SequenceSite n where
  toFun v := ⟨v.1, ⟨(rowEmbedding (L.length v.1) (g v.1) v.2).val,
    by rw [← hlen v.1]; exact (rowEmbedding (L.length v.1) (g v.1) v.2).is_lt⟩⟩
  inj' := by
    rintro ⟨r, s⟩ ⟨r', t⟩ h
    have hr : r = r' := congrArg Sigma.fst h
    subst r'
    have hv : (rowEmbedding (L.length r) (g r) s).val =
        (rowEmbedding (L.length r) (g r) t).val := by
      have ht : (⟨(rowEmbedding (L.length r) (g r) s).val,
          by rw [← hlen r]; exact (rowEmbedding (L.length r) (g r) s).is_lt⟩ : Fin (n r)) =
        ⟨(rowEmbedding (L.length r) (g r) t).val,
          by rw [← hlen r]; exact (rowEmbedding (L.length r) (g r) t).is_lt⟩ := by simpa using h
      exact congrArg (fun v : Fin (n r) => v.val) ht
    have hs := (rowEmbedding (L.length r) (g r)).injective (Fin.ext hv)
    subst t
    rfl

end

end
end ConsistentScan

namespace ConsistentScanChallenge
open ConsistentScan
open scoped BigOperators Classical
noncomputable section

section


theorem gapCount_ofGapCounts {b slack : ℕ} (f : Fin (b + 1) → ℕ)
    (hf : (∑ j, f j) = slack) (j : Fin (b + 1)) :
    gapCount (ofGapCounts f hf) j = f j := by
  sorry

theorem rowPlacement_card (b slack : ℕ) :
    Fintype.card (RowPlacement b slack) = (slack + b).choose b := by
  sorry

theorem rowEmbedding_injective {b slack : ℕ} (ℓ : Fin b → ℕ)
    (hℓ : ∀ j, 0 < ℓ j) :
    Function.Injective (fun g : RowPlacement b slack => rowEmbedding ℓ g) := by
  sorry

end

section
variable {K : Type*} [CommSemiring K]

theorem marginal_injective {U V A : Type*}
    [Fintype U] [Fintype V] [Fintype A]
    (ι : V ↪ U) (p : U → A → K)
    (hp : ∀ u, ∑ a, p u a = 1)
    (h : (V → A) → K) :
    (∑ x : U → A, (∏ u, p u (x u)) * h (fun v => x (ι v))) =
    ∑ y : V → A, (∏ v, p (ι v) (y v)) * h y := by
  sorry

end

section
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
variable {S : Type*} [Fintype S] {E : S → Type*}
    [∀ s, Fintype (E s)] [∀ s, Nonempty (E s)]

theorem tail_superuniform (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (score : Ω → ℤ) (a : ℚ) (ha : 0 ≤ a) :
    eventMass w (fun x => tail w score (score x) ≤ a) ≤ a := by
  sorry

end

section
variable {Ω C : Type*} [Fintype Ω] [Fintype C]

theorem coefficient_convolution (p q : Polynomial ℚ) (n : ℕ) :
    (p * q).coeff n = convolution p.coeff q.coeff n := by
  sorry

theorem integer_tail_from_coefficients (w : Ω → ℚ) (score : Ω → ℕ)
    (B : ℕ) (t : ℤ) (hB : ∀ x, score x ≤ B) :
    (∑ s ∈ Finset.range (B + 1), if t ≤ (s : ℤ) then (scorePGF w score).coeff s else 0) =
      eventMass w (fun x => t ≤ (score x : ℤ)) := by
  sorry

theorem bucket_elimination_step {J A R : Type*} [Fintype J] [Fintype A]
    [CommSemiring R] (B : Finset J) (a₀ : A) (f : J → A → R)
    (hout : ∀ j ∉ B, ∀ a, f j a = f j a₀) :
    (∑ a, ∏ j, f j a) =
      (∏ j ∈ Finset.univ \ B, f j a₀) * (∑ a, ∏ j ∈ B, f j a) := by
  sorry

end

section
variable {V E C A : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype A]

theorem graphPGF_columns (col : V → C) (left right : E → V)
    (hc : ∀ e, col (left e) = col (right e))
    (p : V → A → ℚ) (σ : A → A → ℕ) :
    scorePGF (fun x : V → A => ∏ v, p v (x v)) (graphScore left right σ) =
      ∏ c, scorePGF (fun x : ColumnSite col c → A => ∏ v, p v.val (x v))
        (localColumnScore col left right hc σ c) := by
  sorry

end

section


theorem place_injective {R : Type*} (L : Layout R) :
    Function.Injective (place L) := by
  sorry

theorem fragment_placement {R : Type*} {L : Layout R}
    (f : Fragment L) (g : Placement L) (t : Fin f.size) :
    ((place L g (f.leftSite t)).2).val =
        blockStart (L.length f.leftRow) (g f.leftRow) f.leftBlock + f.leftStart + t.val ∧
    ((place L g (f.rightSite t)).2).val =
        blockStart (L.length f.rightRow) (g f.rightRow) f.rightBlock + f.rightStart + t.val := by
  sorry

theorem consistency_placed {R : Type*} {L : Layout R}
    (fs : List (Fragment L)) (H : Consistency fs) (g : Placement L)
    (r : R) (s t : Σ j : Fin (L.blocks r), Fin (L.length r j))
    (hst : rowEmbedding (L.length r) (g r) s < rowEmbedding (L.length r) (g r) t) :
    H.col ⟨r, s⟩ < H.col ⟨r, t⟩ := by
  sorry

theorem source_tail_marginal {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (g : Placement L) (t : ℤ) :
    tail (inputMass L p) (fun x => score (fun v => x (place L g v))) t =
      tail (shapeMass L p) score t := by
  sorry

theorem source_first_moment {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (t : ℤ) :
    (∑ x : InputSite L → A, inputMass L p x *
      ∑ g : Placement L, if t ≤ score (fun v => x (place L g v)) then (1 : ℚ) else 0) =
      (∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t := by
  sorry

theorem source_scan_bound_clipped {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (hn : ∀ r a, 0 ≤ p r a) (score : (Site L → A) → ℤ) (t : ℤ) :
    eventMass (inputMass L p)
      (fun x => ∃ g : Placement L, t ≤ score (fun v => x (place L g v))) ≤
      min 1 ((∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t) := by
  sorry

theorem sourcePGF_columns {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (fs : List (Fragment L)) (H : Consistency fs)
    (p : R → A → ℚ) (σ : A → A → ℕ) :
    scorePGF (shapeMass L p) (sourceNatScore fs σ) =
      ∏ c, scorePGF
        (fun x : ColumnSite H.col c → A => ∏ v, p v.val.1 (x v))
        (localColumnScore H.col
          (fun e : {e // e ∈ fragmentEdges fs} => e.val.1)
          (fun e => e.val.2) (consistency_edges fs H) σ c) := by
  sorry

theorem source_score_shift {R A : Type*} {L : Layout R}
    (fs : List (Fragment L)) (σ : A → A → ℤ) (m : ℤ)
    (hm : ∀ a b, m ≤ σ a b) (x : Site L → A) :
    (sourceNatScore fs (fun a b => (σ a b - m).toNat) x : ℤ) =
      sourceScore fs σ x - (fragmentEdges fs).card * m := by
  sorry

theorem source_shifted_tail {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (fs : List (Fragment L))
    (σ : A → A → ℤ) (m : ℤ) (hm : ∀ a b, m ≤ σ a b) (t : ℤ) :
    tail (shapeMass L p) (sourceScore fs σ) t =
      eventMass (shapeMass L p) (fun x =>
        t - (fragmentEdges fs).card * m ≤
          (sourceNatScore fs (fun a b => (σ a b - m).toNat) x : ℤ)) := by
  sorry

end

section


theorem singleton_placement_count (n : ℕ) :
    Fintype.card (Placement (singletonLayout n)) = 1 := by
  sorry

theorem singleton_fragment_edges {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    fragmentEdges (singletonFragments E hne) =
      E.image (fun e => (singletonSite e.1, singletonSite e.2)) := by
  sorry

theorem singleton_source_score {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (x : Fin n → Fin 4) :
    sourceNatScore (singletonFragments E hne) fourMatch (singletonAssignments n x) =
      monochromatic E x := by
  sorry

theorem singleton_full_sequence_tail {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (g : Placement (singletonLayout n)) (t : ℕ) :
    tail (inputMass (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)))
      (fun x => (sourceNatScore (singletonFragments E hne) fourMatch
        (fun v => x (place (singletonLayout n) g v)) : ℤ)) (t : ℤ) =
      singletonTail E hne t := by
  sorry

theorem singleton_tail_count {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (t : ℕ) :
    (4 : ℚ) ^ n * singletonTail E hne t =
      ∑ x : Fin n → Fin 4, if t ≤ monochromatic E x then (1 : ℚ) else 0 := by
  sorry

theorem powers_from_tail_counts {Ω : Type*} [Fintype Ω]
    (score : Ω → ℕ) (m : ℕ) (hb : ∀ x, score x ≤ m) :
    (∑ x, (2 : ℚ) ^ score x) = (Fintype.card Ω : ℚ) +
      ∑ t ∈ Finset.range m, (2 : ℚ) ^ t *
        ∑ x, if t + 1 ≤ score x then (1 : ℚ) else 0 := by
  sorry

theorem literal_source_potts {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ x : Fin n → Fin 4, (2 : ℚ) ^ monochromatic E x) =
      (4 : ℚ) ^ n * (1 + ∑ t ∈ Finset.range E.card,
        (2 : ℚ) ^ t * singletonTail E hne (t + 1)) := by
  sorry

end

section


theorem calibrated_source_catalogue {R A S : Type*}
    [Fintype R] [Fintype A] [Fintype S]
    (n : R → ℕ) (L : S → Layout R)
    (hlen : ∀ s r, occupied ((L s).length r) + (L s).slack r = n r)
    (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1) (hn : ∀ r a, 0 ≤ p r a)
    (score : (s : S) → (Site (L s) → A) → ℤ)
    (prior : S → ℚ) (hprior : ∀ s, 0 < prior s) (htotal : ∑ s, prior s ≤ 1)
    (a : ℚ) (ha : 0 ≤ a) (ha1 : a < 1) :
    eventMass (sequenceMass n p) (fun x => ∃ (s : S) (g : Placement (L s)),
      min 1 (((∏ r, (((L s).slack r + (L s).blocks r).choose ((L s).blocks r) : ℚ)) *
        tail (shapeMass (L s) p) (score s)
          (score s (fun v => x (placeInto (L s) n (hlen s) g v)))) / prior s) ≤ a) ≤ a := by
  sorry

theorem sequence_mass_one {R A : Type*} [Fintype R] [Fintype A]
    (n : R → ℕ) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1) :
    (∑ x : SequenceSite n → A, sequenceMass n p x) = 1 := by
  sorry

end

end
end ConsistentScanChallenge
