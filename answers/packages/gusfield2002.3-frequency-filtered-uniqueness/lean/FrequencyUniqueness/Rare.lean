module

public import FrequencyUniqueness.Boundary
public import FrequencyUniqueness.SamplingDefs

public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

theorem rooted_implies_compatible {X C : Type*} (H : X → C → Bool)
    (h : RootCompatible H) : Compatible H := by
  intro c d
  rcases h c d with dis | sub | sub
  · exact ⟨true,true,dis⟩
  · exact ⟨true,false,fun x h => (by decide : true ≠ false) ((sub x h.1).symm.trans h.2)⟩
  · exact ⟨false,true,fun x h => (by decide : true ≠ false) ((sub x h.2).symm.trans h.1)⟩

theorem unique_rooted {n m : ℕ} (H : Matrix n m) (h : UniquePhase H) : RootUnique H :=
  fun K k hg => h K (rooted_implies_compatible K k) hg

theorem rooted_failure_subset {n m : ℕ} (H : Matrix n m) : badRoot H ⊆ badPhase H := by
  intro σ h
  exact mem_filter.mpr ⟨mem_univ _,fun u => (mem_filter.mp h).2 (unique_rooted _ u)⟩

theorem rooted_filtered {n m : ℕ} (H : Matrix n m) (h : RootCompatible H)
    (s : ℕ) (hs : 0 < s) (hb : Balanced H s) :
    probability (badRoot H) ≤ ((2*n/s : ℕ) : ℚ) * noHitProbability n s :=
  (probability_mono (rooted_failure_subset H)).trans
    (filtered_uniqueness_bound H (rooted_implies_compatible H h) s hs hb)

theorem relocate_rooted {X C : Type*} [DecidableEq X] [DecidableEq C]
    (H : X → C → Bool) (hH : RootCompatible H) (c : C) (v : X) :
    RootCompatible (relocate H c v) := by
  have single (d : C) :
      (∀ x, ¬(relocate H c v x c = true ∧ relocate H c v x d = true)) ∨
      (∀ x, relocate H c v x c = true → relocate H c v x d = true) := by
    by_cases yes : relocate H c v v d = true
    · right
      intro x hx
      have e : x = v := by simpa [relocate] using hx
      exact e.symm ▸ yes
    · left
      rintro x ⟨hx,hd⟩
      have e : x = v := by simpa [relocate] using hx
      exact yes (e ▸ hd)
  intro d e
  by_cases hd : d = c
  · subst d
    rcases single e with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases he : e = c
  · subst e
    rcases single d with h | h
    · exact Or.inl (fun x p => h x p.symm)
    · exact Or.inr (Or.inr h)
  simpa only [relocate,ite_eq_right hd,ite_eq_right he] using hH d e

theorem private_separation {n m : ℕ} (H : Matrix n m) (hH : RootCompatible H)
    (i : Fin n) (c d : Fin m) (hcd : c ≠ d)
    (hc : PrivateAt H c (i, false)) (hd : H (i,false) d ≠ H (i,true) d) :
    ¬RootUnique H := by
  let K := relocate H c (i,true)
  have col (x : Copy n) : H x c = decide (x = (i,false)) := by
    exact Bool.eq_iff_iff.mpr (by simpa using hc x)
  have dosage_eq : SameGenotypes H K := by
    intro j e
    by_cases he : e = c
    · subst e
      rw [col, col]
      by_cases hji : j = i
      · subst j
        simp [K,relocate,dosage]
      · simp [K,relocate,dosage,hji]
    · simp [K,relocate,he]
  intro h
  rcases h K (relocate_rooted H hH c (i,true)) dosage_eq i with same | swap
  · have he := congrFun same.1 c
    simp [K,relocate,col] at he
  · exact hd (by simpa [K,relocate,hcd.symm] using congrFun swap.1 d)

theorem clade_compatibility {n m : ℕ} {t : Lengths n} (ht : RootedLengths t)
    (w : Sites n m) (hw : ∀ i, 0 < t (w i)) : RootCompatible (hap w) := by
  intro c d
  rcases ht.nested _ _ (hw c) (hw d) with dis | sub | sub
  · left
    intro x
    simp [hap]
    exact fun h k => disjoint_left.mp dis h k
  · right; left
    intro x
    simp [hap]
    exact fun hx => sub hx
  · right; right
    intro x
    simp [hap]
    exact fun hx => sub hx

theorem pendant_delay {n : ℕ} {t : Lengths n} (ht : RootedLengths t)
    (i : Fin n) : ∃ y, (i,false) ≠ y ∧ delay t (i,false) y = t {(i,false)} := by
  let x : Copy n := (i,false)
  let F := univ.filter (fun A : Clade n => 0 < t A ∧ x ∈ A ∧ A ≠ {x})
  have aux : ∃ y, x ≠ y ∧ ∀ A ∈ F, y ∈ A := by
    by_cases ne : F.Nonempty
    · obtain ⟨A,hA,minA⟩ := exists_min_image F Finset.card ne
      obtain ⟨pos,mem,diff⟩ := (mem_filter.mp hA).2
      obtain ⟨y,hy,hxy⟩ : ∃ y ∈ A, x ≠ y := by
        by_contra! no
        apply diff
        ext y
        exact ⟨fun h => mem_singleton.mpr (no y h).symm,fun h => (mem_singleton.mp h).symm ▸ mem⟩
      refine ⟨y,hxy,?_⟩
      intro B hB
      obtain ⟨p,q,_⟩ := (mem_filter.mp hB).2
      rcases ht.nested _ _ pos p with dis | sub | sub
      · exact (disjoint_left.mp dis mem q).elim
      · exact sub hy
      · exact (eq_of_subset_of_card_le sub (minA _ hB)).symm ▸ hy
    · exact ⟨(i,true),by simp [x],fun _ h => (ne ⟨_,h⟩).elim⟩
  obtain ⟨y,hxy,mem⟩ := aux
  refine ⟨y,hxy,?_⟩
  change delay t x y = t {x}
  unfold delay
  rw [sum_eq_single {x}]
  · simp [separates,hxy.symm]
  · intro A _ hA
    split
    next hs =>
      exact (ht.nonneg _).eq_or_lt.resolve_right (fun pos =>
        hs.2 (mem A (mem_filter.mpr ⟨mem_univ _,pos,hs.1,hA⟩))) |>.symm
    · rfl
  · simp

end FrequencyUniqueness
