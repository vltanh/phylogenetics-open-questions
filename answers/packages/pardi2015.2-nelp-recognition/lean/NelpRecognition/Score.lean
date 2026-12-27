module

public import NelpRecognition.Replacement

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {I J T : Type} {n : ℕ}

theorem score_budget (Y S : Finset T) (h : loss Y S < Y.card) :
    (Y ∩ S).Nonempty ∧ S.card < 2 * Y.card := by
  have a := card_sdiff_add_card_inter Y S
  have b := card_sdiff_add_card_inter S Y
  rw [inter_comm S Y] at b
  unfold loss at h
  exact ⟨card_pos.mp (by omega),by omega⟩

theorem trimming (Y S F : Finset T) (keep : Y ∩ S ⊆ F) (sub : F ⊆ S) :
    loss Y F ≤ loss Y S := by
  have a : Y \ F ⊆ Y \ S := by
    intro t ht
    obtain ⟨h,n⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨h,fun b => n (keep (mem_inter.mpr ⟨h,b⟩))⟩
  exact Nat.add_le_add (card_le_card a) (card_le_card (sdiff_subset_sdiff sub (Subset.refl _)))

private theorem image_count (P : Finset I) (f g : I → J)
    (same : ∀ i j, f i = f j ↔ g i = g j) :
    (P.image f).card = (P.image g).card := by
  have exists_pre (u) (hu : u ∈ P.image f) : ∃ i ∈ P, f i = u := mem_image.mp hu
  choose a ha e using exists_pre
  refine card_bij (fun u h => g (a u h)) (fun u h => mem_image_of_mem _ (ha u h)) ?_ ?_
  · intro u hu v hv he
    exact (e u hu).symm.trans (((same ..).mpr he).trans (e v hv))
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨f i,mem_image_of_mem _ hi,(same ..).mp (e _ _)⟩

theorem preserve_score (M : ℚ) (obs : Finset ℚ) (x : Fin n → ℝ)
    (h : inRange M x) (pos : ∀ i, 0 < x i)
    (Y : Finset (J → ℝ)) (known : ∀ t ∈ Y, ∀ j, ∃ d ∈ obs, t j = (d : ℝ))
    (P : Finset I) (paths : I → J → Finset (Fin n)) :
    ∃ y : Fin n → ℚ, (∀ i, 0 < y i) ∧
      (∀ u ∈ allCodes P paths (liftRat y), ∀ j,
        ∃ d ∈ dictionary n obs M, u j = (d : ℝ)) ∧
      (∀ i j, x i = x j ↔ y i = y j) ∧
      Y ∩ allCodes P paths x = Y ∩ allCodes P paths (liftRat y) ∧
      loss Y (allCodes P paths x) = loss Y (allCodes P paths (liftRat y)) := by
  obtain ⟨y,positive,dict,same,fixed⟩ := rational_replacement M obs x h pos
  let f (z : Fin n → ℝ) (i : I) (j : J) := ∑ a ∈ paths i j, z a
  have size : (allCodes P paths x).card = (allCodes P paths (liftRat y)).card := by
    apply image_count P (f x) (f (liftRat y))
    intro i j
    simp only [funext_iff,f,liftRat,← Rat.cast_sum,Rat.cast_inj,same]
  have hits : Y ∩ allCodes P paths x = Y ∩ allCodes P paths (liftRat y) := by
    ext t
    rw [mem_inter,mem_inter,and_congr_right_iff]
    intro ht
    have eq (i : I) : f x i = t ↔ f (liftRat y) i = t := by
      simp only [funext_iff]
      apply forall_congr'
      intro j
      obtain ⟨d,hd,e⟩ := known t ht j
      rw [e]
      simpa [f,liftRat,← Rat.cast_sum] using fixed (paths i j) d hd
    change t ∈ P.image (f x) ↔ t ∈ P.image (f (liftRat y))
    simp only [mem_image,eq]
  refine ⟨y,positive,?_,?_,hits,?_⟩
  · intro u hu j
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ⟨_,dict (paths i j),by simp [liftRat]⟩
  · intro i j
    simpa using same {i} {j}
  · have a := card_sdiff_add_card_inter Y (allCodes P paths x)
    have b := card_sdiff_add_card_inter Y (allCodes P paths (liftRat y))
    have c := card_sdiff_add_card_inter (allCodes P paths x) Y
    have d := card_sdiff_add_card_inter (allCodes P paths (liftRat y)) Y
    rw [inter_comm] at c d
    rw [hits] at a c
    unfold loss
    omega

end NelpRecognition
