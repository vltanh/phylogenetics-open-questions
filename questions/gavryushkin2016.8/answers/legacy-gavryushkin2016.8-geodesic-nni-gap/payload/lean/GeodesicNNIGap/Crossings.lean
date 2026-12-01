import Mathlib

/-!
Affine crossing certificates, exact inversion counts, and the full-measure
simple-crossing condition. These are statements about actual coordinates,
not an assumed itinerary length.
-/

open scoped BigOperators
open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace GeodesicNNIGap

def affine (x y s : ℝ) : ℝ := (1-s)*x+s*y

def crossing (u v : ℝ) : ℝ := u/(u+v)


/-- Common nonzero scaling leaves every pair crossing unchanged. -/
theorem crossing_scale (u v c : ℝ) (hc : c ≠ 0) :
    crossing (c*u) (c*v) = crossing u v := by
  unfold crossing
  rw [← mul_add]
  by_cases h : u+v = 0
  · simp [h]
  · field_simp [hc,h] <;> ring

theorem positive_crossing (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < crossing u v ∧ crossing u v < 1 ∧
      affine (-u) v (crossing u v) = 0 := by
  have hd : 0 < u+v := add_pos hu hv
  refine ⟨div_pos hu hd, (div_lt_one hd).mpr (by linarith), ?_⟩
  unfold affine crossing
  field_simp [ne_of_gt hd]
  ring

theorem crossing_unique (u v s : ℝ) (huv : u+v ≠ 0)
    (h : affine (-u) v s = 0) : s = crossing u v := by
  apply (eq_div_iff huv).mpr
  unfold affine at h
  nlinarith

theorem no_crossing_same_sign (u v s : ℝ) (hu : u < 0) (hv : v < 0)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : affine u v s < 0 := by
  unfold affine
  by_cases he : s = 0
  · subst s
    simpa using hu
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm he)
    have h₁ : (1-s)*u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu.le
    have h₂ : s*v < 0 := mul_neg_of_pos_of_neg hsp hv
    linarith

def inversions {m : ℕ} (b : Fin m → ℝ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ b p.2 < b p.1)

def pairTime {m : ℕ} (a b : Fin m → ℝ) (p : Fin m × Fin m) : ℝ :=
  crossing (a p.2-a p.1) (b p.1-b p.2)

theorem inversion_crossing {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (p : Fin m × Fin m) (hp : p ∈ inversions b) :
    0 < pairTime a b p ∧ pairTime a b p < 1 ∧
      affine (a p.1) (b p.1) (pairTime a b p) =
        affine (a p.2) (b p.2) (pairTime a b p) := by
  obtain ⟨hij, hb⟩ := (Finset.mem_filter.mp hp).2
  have h := positive_crossing (a p.2-a p.1) (b p.1-b p.2)
    (sub_pos.mpr (ha hij)) (sub_pos.mpr hb)
  refine ⟨h.1, h.2.1, ?_⟩
  have hz := h.2.2
  change affine (-(a p.2-a p.1)) (b p.1-b p.2) (pairTime a b p) = 0 at hz
  unfold affine at hz ⊢
  nlinarith [hz]

theorem crossing_implies_inversion {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (hb : Function.Injective b) (i j : Fin m) (hij : i < j) (s : ℝ)
    (hs : 0 < s) (hs' : s < 1)
    (heq : affine (a i) (b i) s = affine (a j) (b j) s) :
    (i,j) ∈ inversions b := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hij, ?_⟩
  by_contra hn
  have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hb h)
  have hblt : b i < b j := lt_of_le_of_ne (le_of_not_gt hn) hne
  have hneg := no_crossing_same_sign (a i-a j) (b i-b j) s
    (sub_neg.mpr (ha hij)) (sub_neg.mpr hblt) hs.le hs'.le
  unfold affine at heq hneg
  nlinarith


/-- An interior collision has the claimed pair time, as an equality rather
than a root-existence assertion. -/
theorem collision_time_unique {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (p : Fin m × Fin m) (hp : p ∈ inversions b) (s : ℝ)
    (heq : affine (a p.1) (b p.1) s = affine (a p.2) (b p.2) s) :
    s = pairTime a b p := by
  obtain ⟨hij,hb⟩ := (Finset.mem_filter.mp hp).2
  have hd : a p.2-a p.1+(b p.1-b p.2) ≠ 0 :=
    ne_of_gt (add_pos (sub_pos.mpr (ha hij)) (sub_pos.mpr hb))
  apply crossing_unique _ _ _ hd
  unfold affine at heq ⊢
  nlinarith

/-- Injectivity of pair times rules out a third coordinate at an event. -/
theorem simple_collision_isolated {m : ℕ} (a b : Fin m → ℝ)
    (ha : StrictMono a) (hb : Function.Injective b)
    (hinj : Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m)))
    (p : Fin m × Fin m) (hp : p ∈ inversions b) (k : Fin m)
    (hki : k ≠ p.1) (hkj : k ≠ p.2) :
    affine (a k) (b k) (pairTime a b p) ≠
      affine (a p.1) (b p.1) (pairTime a b p) := by
  intro heq
  have hs := inversion_crossing a b ha p hp
  rcases lt_or_gt_of_ne (Ne.symm hki) with hik | hki'
  · have hq := crossing_implies_inversion a b ha hb p.1 k hik
      (pairTime a b p) hs.1 hs.2.1 heq.symm
    have ht := collision_time_unique a b ha (p.1,k) hq
      (pairTime a b p) heq.symm
    have hpq := hinj hp hq ht
    exact hkj (congrArg Prod.snd hpq).symm
  · have hq := crossing_implies_inversion a b ha hb k p.1 hki'
      (pairTime a b p) hs.1 hs.2.1 heq
    have ht := collision_time_unique a b ha (k,p.1) hq
      (pairTime a b p) heq
    have hpq := hinj hp hq ht
    exact hki (congrArg Prod.fst hpq).symm

theorem inversion_count_reverse {m : ℕ} (b : Fin m → ℝ) (hb : StrictAnti b) :
    (inversions b).card = m.choose 2 := by
  have he : inversions b = Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) := by
    ext p
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, hb h⟩⟩
  rw [he]
  simpa using (Fintype.card_product_filter_lt (α := Fin m))

theorem simple_event_count {m : ℕ} (a b : Fin m → ℝ)
    (hinj : Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m))) :
    ((inversions b).image (pairTime a b)).card = (inversions b).card :=
  Finset.card_image_of_injOn hinj

/-- A quantitative lower margin for any noncrossing coordinate at a collision. -/
theorem ordering_stable_near (x y x' y' s ε : ℝ)
    (hε : 0 < ε) (hgap : ε < |affine x y s - affine x' y' s|)
    (t : ℝ) (hnear : |(t-s)*((y-x)-(y'-x'))| < ε) :
    (affine x y t - affine x' y' t) * (affine x y s - affine x' y' s) > 0 := by
  have hd : affine x y t-affine x' y' t =
      affine x y s-affine x' y' s + (t-s)*((y-x)-(y'-x')) := by
    unfold affine
    ring
  rw [hd]
  have hsmall := abs_lt.mp hnear
  rcases lt_or_gt_of_ne (show affine x y s-affine x' y' s ≠ 0 by
    intro h; rw [h, abs_zero] at hgap; linarith) with hneg | hpos
  · rw [abs_of_neg hneg] at hgap
    have htneg : affine x y s-affine x' y' s + (t-s)*((y-x)-(y'-x')) < 0 := by linarith
    exact mul_pos_of_neg_of_neg htneg hneg
  · rw [abs_of_pos hpos] at hgap
    have htpos : 0 < affine x y s-affine x' y' s + (t-s)*((y-x)-(y'-x')) := by linarith
    exact mul_pos htpos hpos


/-- At an isolated collision no third coordinate can lie between the colliding
pair in a sufficiently small neighborhood. This is the adjacency bridge. -/
theorem isolated_collision_adjacent_near {ι : Type*} [Fintype ι]
    (u : ι → ℝ → ℝ) (hu : ∀ k, Continuous (u k)) (i j : ι) (s : ℝ)
    (heq : u i s = u j s)
    (hisolated : ∀ k, k ≠ i → k ≠ j → u k s ≠ u i s) :
    ∀ᶠ t in 𝓝 s, ∀ k, k ≠ i → k ≠ j →
      (u k t < u i t ∧ u k t < u j t) ∨
        (u i t < u k t ∧ u j t < u k t) := by
  classical
  apply Filter.eventually_all.mpr
  intro k
  by_cases hki : k = i
  · exact Filter.Eventually.of_forall (by simp [hki])
  by_cases hkj : k = j
  · exact Filter.Eventually.of_forall (by simp [hkj])
  rcases lt_or_gt_of_ne (hisolated k hki hkj) with hlt | hgt
  · have h₁ : ∀ᶠ t in 𝓝 s, u k t < u i t :=
      (isOpen_lt (hu k) (hu i)).mem_nhds hlt
    have h₂ : ∀ᶠ t in 𝓝 s, u k t < u j t :=
      (isOpen_lt (hu k) (hu j)).mem_nhds (by simpa only [← heq] using hlt)
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    exact fun _ _ => Or.inl ⟨ht₁,ht₂⟩
  · have h₁ : ∀ᶠ t in 𝓝 s, u i t < u k t :=
      (isOpen_lt (hu i) (hu k)).mem_nhds hgt
    have h₂ : ∀ᶠ t in 𝓝 s, u j t < u k t :=
      (isOpen_lt (hu j) (hu k)).mem_nhds (by simpa only [← heq] using hgt)
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    exact fun _ _ => Or.inr ⟨ht₁,ht₂⟩

def coordinateRank {ι : Type*} [Fintype ι] (h : ι → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun k => h k < h i)).card

/-- A unique sorted coordinate without another value between it and the next
one has consecutive rank, not merely a crossing certificate. -/
theorem consecutive_ranks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (hinj : Function.Injective h) (i j : ι) (hij : h i < h j)
    (hgap : ∀ k, ¬ (h i < h k ∧ h k < h j)) :
    coordinateRank h j = coordinateRank h i + 1 := by
  have he : Finset.univ.filter (fun k => h k < h j) =
      insert i (Finset.univ.filter (fun k => h k < h i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hk
      rcases lt_trichotomy (h k) (h i) with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl (hinj heq)
      · exact False.elim (hgap k ⟨hgt,hk⟩)
    · rintro (rfl | hk)
      · exact hij
      · exact hk.trans hij
  unfold coordinateRank
  rw [he, Finset.card_insert_of_notMem (by simp)]

/-- The unique crossing reverses the two orders with a nonzero slope. -/
theorem crossing_order_reverses (u v s : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (affine (-u) v s < 0 ↔ s < crossing u v) ∧
      (0 < affine (-u) v s ↔ crossing u v < s) := by
  have hd : 0 < u+v := add_pos hu hv
  unfold affine crossing
  constructor
  · rw [lt_div_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ hd]
    constructor <;> intro h <;> nlinarith

abbrev OrderedPair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev DistinctPairs (m : ℕ) := {pq : OrderedPair m × OrderedPair m // pq.1 ≠ pq.2}

/-- A linear equation in the second endpoint detecting coincident pair crossings. -/
def coincidence {m : ℕ} (a : Fin m → ℝ) (p q : OrderedPair m) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun b := (a q.val.2-a q.val.1)*(b p.val.1-b p.val.2) -
    (a p.val.2-a p.val.1)*(b q.val.1-b q.val.2)
  map_add' := by intro b c; simp only [Pi.add_apply]; ring
  map_smul' := by intro c b; simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem unique_endpoint {m : ℕ} (p q : OrderedPair m) (hpq : p ≠ q) :
    (p.val.1 ≠ q.val.1 ∧ p.val.1 ≠ q.val.2) ∨
      (p.val.2 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2) := by
  have hp := p.property
  have hq := q.property
  by_cases h₁ : p.val.1 = q.val.1
  · right
    constructor
    · intro h; have := ne_of_lt hp; exact this (h₁.trans h.symm)
    · intro h₂
      apply hpq
      apply Subtype.ext
      exact Prod.ext h₁ h₂
  · by_cases h₂ : p.val.1 = q.val.2
    · right
      constructor <;> intro h
      · have hx : p.val.2 < p.val.1 := by simpa [h₂, h] using hq
        exact (not_lt_of_ge hp.le) hx
      · exact (ne_of_lt hp) (h₂.trans h.symm)
    · exact Or.inl ⟨h₁,h₂⟩

theorem coincidence_ne_zero {m : ℕ} (a : Fin m → ℝ) (ha : StrictMono a)
    (p q : OrderedPair m) (hpq : p ≠ q) : coincidence a p q ≠ 0 := by
  have hq : 0 < a q.val.2-a q.val.1 := sub_pos.mpr (ha q.property)
  have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  intro hz
  rcases unique_endpoint p q hpq with h | h
  · have he := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ =>
        f (Pi.single p.val.1 1)) hz
    have hq₁ := Ne.symm h.1
    have hq₂ := Ne.symm h.2
    have hp₂ := Ne.symm hpne
    simp [coincidence, hp₂, hq₁, hq₂] at he
    linarith
  · have he := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ =>
        f (Pi.single p.val.2 1)) hz
    have hq₁ := Ne.symm h.1
    have hq₂ := Ne.symm h.2
    simp [coincidence, hpne, hq₁, hq₂] at he
    linarith

def GenericSecond {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  ∀ p q : OrderedPair m, p ≠ q → coincidence a p q b ≠ 0

theorem pair_time_injective_generic {m : ℕ} (a b : Fin m → ℝ)
    (ha : StrictMono a) (hg : GenericSecond a b) :
    Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m)) := by
  intro p hp q hq heq
  obtain ⟨hpi, hpb⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hqi, hqb⟩ := (Finset.mem_filter.mp hq).2
  by_contra hpq
  have hd₁ : a p.2-a p.1+(b p.1-b p.2) ≠ 0 :=
    ne_of_gt (add_pos (sub_pos.mpr (ha hpi)) (sub_pos.mpr hpb))
  have hd₂ : a q.2-a q.1+(b q.1-b q.2) ≠ 0 :=
    ne_of_gt (add_pos (sub_pos.mpr (ha hqi)) (sub_pos.mpr hqb))
  have hneq := hg ⟨p,hpi⟩ ⟨q,hqi⟩ (fun h => hpq (congrArg Subtype.val h))
  apply hneq
  change (a q.2-a q.1)*(b p.1-b p.2) -
    (a p.2-a p.1)*(b q.1-b q.2) = 0
  unfold pairTime crossing at heq
  have hc := (div_eq_div_iff hd₁ hd₂).mp heq
  nlinarith

theorem finite_linear_generic {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]
    (μ : Measure E) [IsAddHaarMeasure μ] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) :
    (∀ᵐ x ∂μ, ∀ i, L i x ≠ 0) ∧
      IsOpen {x : E | ∀ i, L i x ≠ 0} ∧ Dense {x : E | ∀ i, L i x ≠ 0} := by
  have hae : ∀ᵐ x ∂μ, ∀ i, L i x ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have hn : LinearMap.ker (L i) ≠ ⊤ := by
      intro h
      exact hL i (LinearMap.ker_eq_top.mp h)
    have hzero := addHaar_submodule μ (LinearMap.ker (L i)) hn
    change μ {x | L i x = 0} = 0 at hzero
    exact ae_iff.mpr (by simpa only [not_not] using hzero)
  refine ⟨hae, ?_, MeasureTheory.Measure.dense_of_ae hae⟩
  have he : {x : E | ∀ i, L i x ≠ 0} = ⋂ i, {x : E | L i x ≠ 0} := by ext x; simp
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun (L i).continuous_of_finiteDimensional continuous_const

theorem generic_second_full_measure {m : ℕ} (a : Fin m → ℝ) (ha : StrictMono a) :
    (∀ᵐ b ∂volume, GenericSecond a b) ∧
      IsOpen {b | GenericSecond a b} ∧ Dense {b | GenericSecond a b} := by
  have h := finite_linear_generic (E := Fin m → ℝ) (ι := DistinctPairs m) volume
    (fun pq => coincidence a pq.val.1 pq.val.2)
    (fun pq => coincidence_ne_zero a ha pq.val.1 pq.val.2 pq.property)
  have he : (fun b : Fin m → ℝ => ∀ pq : DistinctPairs m,
      coincidence a pq.val.1 pq.val.2 b ≠ 0) = GenericSecond a := by
    funext b
    apply propext
    constructor
    · intro h p q hpq
      exact h ⟨(p,q), hpq⟩
    · intro h pq
      exact h _ _ pq.property
  simpa only [he] using h

end GeodesicNNIGap
