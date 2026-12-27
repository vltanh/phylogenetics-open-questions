module
public import SmallDuplication.Concordance
public import SmallDuplication.FastApplications

@[expose] public noncomputable section
namespace SmallDuplication
open MeasureTheory
open scoped BigOperators Classical

theorem sorted_margin {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (T : Hierarchy S) (H : SortedTree F.tree T)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : Option (Edge F.tree)) (hr : AllowedRoot F r) : 1 ≤ margin F r S Q b := by
  obtain ⟨f,ha,hd⟩ := H.representatives Q
  cases r with
  | none =>
    have small : leafCount F ≤ 1 := hr
    have := leaves_of_labels (F := F) ha.1
    omega
  | some e =>
    change IsBinaryTree F.tree ∧ RootMinimum e at hr
    have hi : 0 < (classes e Q (S Q)).card := (class_positive hr.1 _ _ _).mpr
      ⟨f,(H.invariant e hr.2 Q f).mp ha,hd⟩
    have hz : ¬0 < (classes e Q b).card := by
      rw [class_positive hr.1]
      rintro ⟨q,h,d⟩
      exact hb (sorted_split hr.1 H e hr.2 Q q b h d)
    simp only [margin,score,Nat.eq_zero_of_not_pos hz,Nat.cast_zero,sub_zero]
    exact_mod_cast (show 1 ≤ (classes e Q (S Q)).card from hi)

def SortedLaws.toLow {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {C : CoupledDLCoal (Ω := Ω) n} {S : Quartet n → Split} {D : Distances n}
    {R : Rates} {P : CalendarPaths n} {gamma : ℝ}
    (L : SortedLaws C S D R P gamma) (hp : ValidParameters D R) :
    LowILSLaws C S D R P gamma where
  unsorted := L.unsorted
  gapSum := L.gapSum
  measurable_loss := L.measurable_loss
  measurable_unsorted := L.measurable_unsorted
  gap_nonneg := L.gap_nonneg
  gap_integrable := L.gap_integrable
  spine_expectation := L.spine_expectation
  loss_exposure := L.loss_exposure
  sorting_condition := L.sorting_condition
  sorted_nonempty := by
    intro w hw
    let q : Quartet n := ⟨Fin.castLEEmb hp.quartets_exist, Fin.strictMono_castLE hp.quartets_exist⟩
    obtain ⟨_,ha,_⟩ := (L.history w hw).representatives q
    exact lt_of_lt_of_le (by decide : 0 < 2) (leaves_of_labels (F := C.family w) ha.1)
  sorted_margin := fun w hw => SmallDuplication.sorted_margin (C.family w) S L.species (L.history w hw)

theorem pointwise_lower_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R)
    (ω : Ω) (r : Option (Edge (C.family ω).tree)) (hr : AllowedRoot (C.family ω) r)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    lowerMargin (C.family ω) S Q b ≤ margin (C.family ω) r S Q b := by
  have _ := hb
  exact lower_all _ S (h.leafCount_le ω) (h.no_birth_single ω) r hr Q b

theorem expected_quartet_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : (ω : Ω) → Option (Edge (C.family ω).tree))
    (hr : ∀ ω, AllowedRoot (C.family ω) (r ω))
    (hm : Integrable (fun ω => margin (C.family ω) (r ω) S Q b) C.law) :
    delta D R ≤ (∫ ω, margin (C.family ω) (r ω) S Q b ∂C.law) := by
  exact expected_quartet_margin_of_pw C S D R h hp Q b hb r hr hm
    (pointwise_lower_margin C _ D R h)

theorem unrestricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      failureBound D R k := by
  exact unrestricted_failure_probability_of_pw C topology target hinj D R h hp hk hδ keepOnlyNonempty
    (pointwise_lower_margin C _ D R h)

theorem restricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      failureBound D R k + (1 - witnessProbability C D R)^k := by
  exact restricted_failure_probability_of_pw C topology target hinj D R h hp hk hδ keepOnlyNonempty candidates hretains
    (pointwise_lower_margin C _ D R h)

theorem low_ils_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C S D R P gamma) :
    (∀ w (Q : Quartet n) (b : Split), b ≠ S Q →
      ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
        fastLowerMargin C low.unsorted w ≤ margin (C.family w) r S Q b) ∧
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) ∧
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R := by
  exact fast_moments_of_bound C S D R P gamma h hp hg low
    (fun w Q b r hr => margin_bound _ (h.leafCount_le w) Q _ b r hr)

theorem from_history_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : SortedLaws C S D R P gamma) :
    (∀ w (Q : Quartet n) (b : Split), b ≠ S Q →
      ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
        fastLowerMargin C low.unsorted w ≤ margin (C.family w) r S Q b) ∧
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) ∧
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R := by
  exact low_ils_margin_moments C S D R P gamma h hp hg (low.toLow hp)

theorem low_ils_unrestricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      fastFailureBound D R P gamma k := by
  exact low_ils_unrestricted_failure_of_bound C topology target hinj D R P gamma h hp hg low hk hMargin keepOnlyNonempty
    (fun w Q b r hr => margin_bound _ (h.leafCount_le w) Q _ b r hr)

theorem from_history_unrestricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : SortedLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      fastFailureBound D R P gamma k := by
  exact low_ils_unrestricted_failure C topology target hinj D R P gamma h hp hg (low.toLow hp) hk hMargin keepOnlyNonempty

theorem low_ils_restricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k := by
  exact low_ils_restricted_failure_of_bound C topology target hinj D R P gamma h hp hg low hk hMargin keepOnlyNonempty candidates hretains
    (fun w Q b r hr => margin_bound _ (h.leafCount_le w) Q _ b r hr)

theorem from_history_restricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : SortedLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k := by
  exact low_ils_restricted_failure C topology target hinj D R P gamma h hp hg (low.toLow hp) hk hMargin keepOnlyNonempty candidates hretains

end SmallDuplication
