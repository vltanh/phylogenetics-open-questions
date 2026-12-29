module

public import MigrationCounts.Samples

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]

theorem cell_combine (c : L → D) (s : Finset L) (x : Counts D) (a : Allocations c s x)
    (d : D) : (cell c s d).filter (fun l => l ∈ combine c s x a) = (a d).val := by
  ext l
  rw [mem_filter]
  have h := fun j => (mem_powersetCard.mp (a j).property).1
  constructor
  · rintro ⟨hl,ht⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    have he : d = j := (mem_filter.mp hl).2.symm.trans (mem_filter.mp (h j hj)).2
    subst j
    exact hj
  · exact fun hl => ⟨h d hl, mem_biUnion.mpr ⟨d, mem_univ _, hl⟩⟩

theorem combine_profile (c : L → D) (s : Finset L) (x : Counts D) (hc : Compatible c s x)
    (a : Allocations c s x) : profile c s (combine c s x a) = x := by
  have he (d : D) : profile c s (combine c s x a) (d,true) = x (d,true) := by
    simpa [profile, cell_combine] using
      (show ((cell c s d).filter fun l => l ∈ combine c s x a).card = x (d,true) by
        rw [cell_combine]
        exact (mem_powersetCard.mp (a d).property).2)
  funext i
  rcases i with ⟨d,b⟩
  cases b with
  | true => exact he d
  | false =>
    have h := profile_compatible c s (combine c s x a) d
    rw [he] at h
    exact Nat.add_right_cancel (h.trans (hc d).symm)

theorem event_card (c : L → D) (s : Finset L) (x : Counts D) (hc : Compatible c s x) :
    (event c s x).card = multiplicity x := by
  have hs : (event c s x) = univ.image (combine c s x) := by
    ext t
    simp only [event, mem_filter, mem_powerset, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨ht,hp⟩
      have he (d : D) : (cell c s d).filter (fun l => l ∈ t) ∈
          (cell c s d).powersetCard (x (d,true)) := by
        apply mem_powersetCard.mpr
        exact ⟨filter_subset _ _, by simpa [profile] using congrFun hp (d,true)⟩
      refine ⟨fun d => ⟨_,he d⟩, ?_⟩
      ext l
      simp only [combine, mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨c l, mem_filter.mpr ⟨ht h, rfl⟩, h⟩⟩
    · rintro ⟨a,rfl⟩
      refine ⟨?_, combine_profile c s x hc a⟩
      intro l hl
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp hl
      exact (mem_filter.mp ((mem_powersetCard.mp (a d).property).1 hd)).1
  have hi : Function.Injective (combine c s x) := by
    intro a b h
    funext d
    apply Subtype.ext
    rw [← cell_combine c s x a d, ← cell_combine c s x b d, h]
  rw [hs, card_image_of_injective _ hi, card_univ, Fintype.card_pi]
  simp only [Fintype.card_coe, card_powersetCard, multiplicity]
  exact prod_congr rfl fun d _ => by rw [hc d]

theorem readout_exact (c : L → D) (s : Finset L) (x : Counts D) (hc : Compatible c s x)
    (f : Payoff D) :
    ∑ t ∈ event c s x, f (profile c s t) = readout f x := by
  rw [readout, ← event_card c s x hc, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

theorem readout_le_one {n : ℕ} (c : L → D) (s : Finset L) (hs : s.card ≤ n)
    (x : Counts D) (hc : Compatible c s x) (f : Payoff D) (hf : Boundary n f)
    (hg : Consistent n f) : readout f x ≤ 1 := by
  rw [← readout_exact c s x hc, ← normalized f hf hg c s hs]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun t _ _ => (hf.1 _ (by rwa [size_profile])).1

omit [DecidableEq L] in
theorem multiplicity_size (c : L → D) (s : Finset L) (x : Counts D) (hc : Compatible c s x) :
    size x = s.card := by
  rw [size, Fintype.sum_prod_type]
  have h := sum_fiberwise_of_maps_to (s := s) (t := univ) (g := c)
    (fun i _ => mem_univ _) (fun _ => 1 : L → ℕ)
  have he : ∑ d, (cell c s d).card = s.card := by simpa [cell] using h
  rw [← he]
  exact sum_congr rfl fun d _ => by rw [Fintype.sum_bool, add_comm, hc]

theorem count_total {n : ℕ} (f : Payoff D) (hf : Boundary n f) (hg : Consistent n f)
    (c : L → D) (s : Finset L) (hs : s.card ≤ n) :
    ∑ x ∈ s.powerset.image (profile c s), readout f x = 1 := by
  have h := sum_fiberwise_of_maps_to (s := s.powerset)
    (t := s.powerset.image (profile c s)) (g := profile c s)
    (fun t ht => mem_image_of_mem _ ht) (fun t => f (profile c s t))
  rw [← normalized f hf hg c s hs, ← h]
  apply sum_congr rfl
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  exact (readout_exact c s _ (profile_compatible c s t) f).symm

theorem readout_interval {n : ℕ} (c : L → D) (s : Finset L) (hs : s.card ≤ n)
    (x : Counts D) (hc : Compatible c s x) (l f u : Payoff D) (ε : ℝ) (h : Tube n l f u ε)
    (hf : Boundary n f) (hg : Consistent n f) :
    Encloses (readout l x) (readout f x) (clipped u x) ∧
    clipped u x - readout l x ≤ multiplicity x * ε := by
  obtain ⟨⟨a,b,e,_⟩,w⟩ := h x (by rwa [multiplicity_size c s x hc])
  have hm : (0:ℝ) ≤ multiplicity x := by positivity
  have h₁ := readout_le_one c s hs x hc f hf hg
  have h₂ : readout f x ≤ readout u x := mul_le_mul_of_nonneg_left e hm
  refine ⟨⟨mul_nonneg hm a, mul_le_mul_of_nonneg_left b hm, le_min h₁ h₂, min_le_left _ _⟩, ?_⟩
  calc
    _ ≤ readout u x - readout l x := sub_le_sub (min_le_right _ _) le_rfl
    _ ≤ _ := by rw [readout, readout, ← mul_sub]; exact mul_le_mul_of_nonneg_left w hm

theorem ascertainable {n : ℕ} (f : Payoff D) (hf : Boundary n f) (hg : Consistent n f)
    (c : L → D) (s : Finset L) (hs : s.card ≤ n) (t : Finset L) (ht : t ⊆ s)
    (hx₀ : profile c s t ≠ profile c s ∅) (hx₁ : profile c s t ≠ profile c s s)
    (h₀₁ : profile c s ∅ ≠ profile c s s) :
    readout f (profile c s t) + readout f (profile c s ∅) + readout f (profile c s s) ≤ 1 := by
  let e : Finset (Counts D) := {profile c s t, profile c s ∅, profile c s s}
  have h : e ⊆ s.powerset.image (profile c s) := by
    intro x hx
    simp only [e, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_image_of_mem _ (mem_powerset.mpr ht)
    · exact mem_image_of_mem _ (by simp)
    · exact mem_image_of_mem _ (by simp)
  have he : ∑ x ∈ e, readout f x ≤ 1 := by
    rw [← count_total f hf hg c s hs]
    apply sum_le_sum_of_subset_of_nonneg h
    intro x hx _
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mul_nonneg (Nat.cast_nonneg _) (hf.1 _ (by rwa [size_profile])).1
  simpa [e, hx₀, hx₁, h₀₁, add_assoc] using he

end MigrationCounts
