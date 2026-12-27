import ConsistentScan.Main

/-! Identical target statements, without importing admitted challenges. -/

namespace ConsistentScanChallenge
open ConsistentScan
open scoped BigOperators Classical
noncomputable section

section


theorem gapCount_ofGapCounts {b slack : ℕ} (f : Fin (b + 1) → ℕ)
    (hf : (∑ j, f j) = slack) (j : Fin (b + 1)) :
    gapCount (ofGapCounts f hf) j = f j := by
  exact ConsistentScan.gapCount_ofGapCounts f hf j

theorem rowPlacement_card (b slack : ℕ) :
    Fintype.card (RowPlacement b slack) = (slack + b).choose b := by
  exact ConsistentScan.rowPlacement_card b slack

theorem rowEmbedding_injective {b slack : ℕ} (ℓ : Fin b → ℕ)
    (hℓ : ∀ j, 0 < ℓ j) :
    Function.Injective (fun g : RowPlacement b slack => rowEmbedding ℓ g) := by
  exact ConsistentScan.rowEmbedding_injective ℓ hℓ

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
  exact ConsistentScan.marginal_injective ι p hp h

end

section
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
variable {S : Type*} [Fintype S] {E : S → Type*}
    [∀ s, Fintype (E s)] [∀ s, Nonempty (E s)]

theorem tail_superuniform (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (score : Ω → ℤ) (a : ℚ) (ha : 0 ≤ a) :
    eventMass w (fun x => tail w score (score x) ≤ a) ≤ a := by
  exact ConsistentScan.tail_superuniform w hw score a ha

end

section
variable {Ω C : Type*} [Fintype Ω] [Fintype C]

theorem coefficient_convolution (p q : Polynomial ℚ) (n : ℕ) :
    (p * q).coeff n = convolution p.coeff q.coeff n := by
  exact ConsistentScan.coefficient_convolution p q n

theorem integer_tail_from_coefficients (w : Ω → ℚ) (score : Ω → ℕ)
    (B : ℕ) (t : ℤ) (hB : ∀ x, score x ≤ B) :
    (∑ s ∈ Finset.range (B + 1), if t ≤ (s : ℤ) then (scorePGF w score).coeff s else 0) =
      eventMass w (fun x => t ≤ (score x : ℤ)) := by
  exact ConsistentScan.integer_tail_from_coefficients w score B t hB

theorem bucket_elimination_step {J A R : Type*} [Fintype J] [Fintype A]
    [CommSemiring R] (B : Finset J) (a₀ : A) (f : J → A → R)
    (hout : ∀ j ∉ B, ∀ a, f j a = f j a₀) :
    (∑ a, ∏ j, f j a) =
      (∏ j ∈ Finset.univ \ B, f j a₀) * (∑ a, ∏ j ∈ B, f j a) := by
  exact ConsistentScan.bucket_elimination_step B a₀ f hout

end

section
variable {V E C A : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype A]

theorem graphPGF_columns (col : V → C) (left right : E → V)
    (hc : ∀ e, col (left e) = col (right e))
    (p : V → A → ℚ) (σ : A → A → ℕ) :
    scorePGF (fun x : V → A => ∏ v, p v (x v)) (graphScore left right σ) =
      ∏ c, scorePGF (fun x : ColumnSite col c → A => ∏ v, p v.val (x v))
        (localColumnScore col left right hc σ c) := by
  exact ConsistentScan.graphPGF_columns col left right hc p σ

end

section


theorem place_injective {R : Type*} (L : Layout R) :
    Function.Injective (place L) := by
  exact ConsistentScan.place_injective L

theorem fragment_placement {R : Type*} {L : Layout R}
    (f : Fragment L) (g : Placement L) (t : Fin f.size) :
    ((place L g (f.leftSite t)).2).val =
        blockStart (L.length f.leftRow) (g f.leftRow) f.leftBlock + f.leftStart + t.val ∧
    ((place L g (f.rightSite t)).2).val =
        blockStart (L.length f.rightRow) (g f.rightRow) f.rightBlock + f.rightStart + t.val := by
  exact ConsistentScan.fragment_placement f g t

theorem consistency_placed {R : Type*} {L : Layout R}
    (fs : List (Fragment L)) (H : Consistency fs) (g : Placement L)
    (r : R) (s t : Σ j : Fin (L.blocks r), Fin (L.length r j))
    (hst : rowEmbedding (L.length r) (g r) s < rowEmbedding (L.length r) (g r) t) :
    H.col ⟨r, s⟩ < H.col ⟨r, t⟩ := by
  exact ConsistentScan.consistency_placed fs H g r s t hst

theorem source_tail_marginal {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (g : Placement L) (t : ℤ) :
    tail (inputMass L p) (fun x => score (fun v => x (place L g v))) t =
      tail (shapeMass L p) score t := by
  exact ConsistentScan.source_tail_marginal L p hp score g t

theorem source_first_moment {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (t : ℤ) :
    (∑ x : InputSite L → A, inputMass L p x *
      ∑ g : Placement L, if t ≤ score (fun v => x (place L g v)) then (1 : ℚ) else 0) =
      (∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t := by
  exact ConsistentScan.source_first_moment L p hp score t

theorem source_scan_bound_clipped {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (hn : ∀ r a, 0 ≤ p r a) (score : (Site L → A) → ℤ) (t : ℤ) :
    eventMass (inputMass L p)
      (fun x => ∃ g : Placement L, t ≤ score (fun v => x (place L g v))) ≤
      min 1 ((∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t) := by
  exact ConsistentScan.source_scan_bound_clipped L p hp hn score t

theorem sourcePGF_columns {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (fs : List (Fragment L)) (H : Consistency fs)
    (p : R → A → ℚ) (σ : A → A → ℕ) :
    scorePGF (shapeMass L p) (sourceNatScore fs σ) =
      ∏ c, scorePGF
        (fun x : ColumnSite H.col c → A => ∏ v, p v.val.1 (x v))
        (localColumnScore H.col
          (fun e : {e // e ∈ fragmentEdges fs} => e.val.1)
          (fun e => e.val.2) (consistency_edges fs H) σ c) := by
  exact ConsistentScan.sourcePGF_columns L fs H p σ

theorem source_score_shift {R A : Type*} {L : Layout R}
    (fs : List (Fragment L)) (σ : A → A → ℤ) (m : ℤ)
    (hm : ∀ a b, m ≤ σ a b) (x : Site L → A) :
    (sourceNatScore fs (fun a b => (σ a b - m).toNat) x : ℤ) =
      sourceScore fs σ x - (fragmentEdges fs).card * m := by
  exact ConsistentScan.source_score_shift fs σ m hm x

theorem source_shifted_tail {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (fs : List (Fragment L))
    (σ : A → A → ℤ) (m : ℤ) (hm : ∀ a b, m ≤ σ a b) (t : ℤ) :
    tail (shapeMass L p) (sourceScore fs σ) t =
      eventMass (shapeMass L p) (fun x =>
        t - (fragmentEdges fs).card * m ≤
          (sourceNatScore fs (fun a b => (σ a b - m).toNat) x : ℤ)) := by
  exact ConsistentScan.source_shifted_tail L p fs σ m hm t

end

section


theorem singleton_placement_count (n : ℕ) :
    Fintype.card (Placement (singletonLayout n)) = 1 := by
  exact ConsistentScan.singleton_placement_count n

theorem singleton_fragment_edges {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    fragmentEdges (singletonFragments E hne) =
      E.image (fun e => (singletonSite e.1, singletonSite e.2)) := by
  exact ConsistentScan.singleton_fragment_edges E hne

theorem singleton_source_score {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (x : Fin n → Fin 4) :
    sourceNatScore (singletonFragments E hne) fourMatch (singletonAssignments n x) =
      monochromatic E x := by
  exact ConsistentScan.singleton_source_score E hne x

theorem singleton_full_sequence_tail {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (g : Placement (singletonLayout n)) (t : ℕ) :
    tail (inputMass (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)))
      (fun x => (sourceNatScore (singletonFragments E hne) fourMatch
        (fun v => x (place (singletonLayout n) g v)) : ℤ)) (t : ℤ) =
      singletonTail E hne t := by
  exact ConsistentScan.singleton_full_sequence_tail E hne g t

theorem singleton_tail_count {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (t : ℕ) :
    (4 : ℚ) ^ n * singletonTail E hne t =
      ∑ x : Fin n → Fin 4, if t ≤ monochromatic E x then (1 : ℚ) else 0 := by
  exact ConsistentScan.singleton_tail_count E hne t

theorem powers_from_tail_counts {Ω : Type*} [Fintype Ω]
    (score : Ω → ℕ) (m : ℕ) (hb : ∀ x, score x ≤ m) :
    (∑ x, (2 : ℚ) ^ score x) = (Fintype.card Ω : ℚ) +
      ∑ t ∈ Finset.range m, (2 : ℚ) ^ t *
        ∑ x, if t + 1 ≤ score x then (1 : ℚ) else 0 := by
  exact ConsistentScan.powers_from_tail_counts score m hb

theorem literal_source_potts {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ x : Fin n → Fin 4, (2 : ℚ) ^ monochromatic E x) =
      (4 : ℚ) ^ n * (1 + ∑ t ∈ Finset.range E.card,
        (2 : ℚ) ^ t * singletonTail E hne (t + 1)) := by
  exact ConsistentScan.literal_source_potts E hne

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
  exact ConsistentScan.calibrated_source_catalogue n L hlen p hp hn score prior hprior htotal a ha ha1

theorem sequence_mass_one {R A : Type*} [Fintype R] [Fintype A]
    (n : R → ℕ) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1) :
    (∑ x : SequenceSite n → A, sequenceMass n p x) = 1 := by
  exact ConsistentScan.sequence_mass_one n p hp

end

end
end ConsistentScanChallenge
