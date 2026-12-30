module

public import SweepTracts.TreeDefs
public import SweepTracts.Triangle

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype A] [DecidableEq I] [DecidableEq A]

theorem own_row {J : Type*} [Fintype J] (j : J → I) (a : J) : j a ∈ rowSet j := by
  exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

omit [DecidableEq A] in
theorem row_uniform {J : Type*} [Fintype J] (w : I → A → ℝ) (j : J → I)
    (hj : uniformRows w j) (i : I) (hi : i ∈ rowSet j) : ∀ a, w i a = uniformCell A := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
  exact hj.2 u

variable (w : I → A → ℝ) (σ : A → Bool) (last : I)

omit [DecidableEq A] in
theorem branch_free (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (hs : branchValid w σ last ρ S s) : branchFree w σ last ρ S s := by
  induction s generalizing S with
  | nil => exact hs
  | cons j s ih =>
    rw [branchValid] at hs
    exact ⟨hs.1.1,hs.2.1,ih _ hs.2.2⟩

theorem root_independent (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (a b c : A ⊕ A) (x y : I → A)
    (he : ∀ i ∉ S, x i = y i) :
    rootMatch σ last ρ a b c x = rootMatch σ last ρ a b c y := by
  induction ρ generalizing S a b c with
  | nil =>
    rw [rootValid] at h
    simp [rootMatch, he _ h.1]
  | cons j ρ ih =>
    obtain ⟨j,k⟩ := j
    rw [rootValid] at h
    have hf (i : I) (hi : i ∈ insert k (rowSet j)) := he i
      (fun hm => Finset.disjoint_left.mp h.2.2.2.1 hm hi)
    have hj (u) := hf (j u) (Finset.mem_insert_of_mem (own_row j u))
    have hg (u v z) := ih _ h.2.2.2.2 u v z
      (fun i hi => he i (fun hm => hi (Finset.mem_union_left _ hm)))
    simp only [rootMatch,hj,hf k (Finset.mem_insert_self ..),hg]

theorem branch_independent (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (h : branchFree w σ last ρ S s) (a b c : A) (x y : I → A)
    (he : ∀ i ∉ S, x i = y i) :
    branchMatch σ last ρ s a b c x = branchMatch σ last ρ s a b c y := by
  induction s generalizing S a b with
  | nil =>
    simp only [branchMatch, root_independent w σ last ρ S h _ _ _ x y he]
  | cons j s ih =>
    rw [branchFree] at h
    have hj (u) := he (j u) (fun hm => Finset.disjoint_left.mp h.2.1 hm (own_row j u))
    have hg (u v) := ih _ h.2.2 u v
      (fun i hi => he i (fun hm => hi (Finset.mem_union_left _ hm)))
    simp only [branchMatch,hj,hg]

theorem root_decomp (j : A ⊕ A → I) (k : I) (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last (S ∪ insert k (rowSet j)) ρ) (a b c : A ⊕ A) (x u : I → A) :
    rootSignal σ last ((j,k)::ρ) a b c (splice (insert k (rowSet j)) x u) =
      change σ (j a) (j b) (j c) k x + rootRestart σ last ρ (j a) (j b) (j c) x u := by
  classical
  have he (p q r) := root_independent w σ last ρ _ h p q r
    (splice (insert k (rowSet j)) x u) u (fun i hi => by
      simp [splice, show i ∉ insert k (rowSet j) from
        fun hm => hi (Finset.mem_union_right _ hm)])
  have hj (t) : splice (insert k (rowSet j)) x u (j t) = x (j t) := by simp [splice,own_row]
  have hk : splice (insert k (rowSet j)) x u k = x k := by simp [splice]
  simp only [rootSignal,dissent,rootMatch,hj,hk,he,change,tripletChange,rootRestart,distinct]
  by_cases h₁ : x (j a) = x (j b)
  · by_cases h₂ : x (j b) = x (j c)
    · cases σ (x k) <;> simp [h₁,h₂]
    · simp [h₁,h₂,neg_div]
  · by_cases h₂ : x (j a) = x (j c)
    · simp [h₂,show x (j c) ≠ x (j b) by rwa [← h₂]]
      norm_num
    · by_cases h₃ : x (j b) = x (j c)
      · simp [h₂,h₃]
        norm_num
      · simp [h₁,h₂,h₃]

omit [Fintype A] [DecidableEq I] in
theorem matching_pair (ρ : List (RootRows A I)) (s : List (A → I)) (a c : A) (x : I → A) :
    branchMatch σ last ρ s a a c x = true := by
  cases s <;> simp [branchMatch]

theorem branch_decomp (ρ : List (RootRows A I)) (j : A → I) (s : List (A → I)) (S : Finset I)
    (h : branchFree w σ last ρ (S ∪ rowSet j) s) (a b c : A) (hab : a ≠ b) (x u : I → A) :
    branchSignal σ last ρ (j::s) a b c (splice (rowSet j) x u) =
      (-(2/3)*(1-uniformCell A)^s.length) * pairContrast (j a) (j b) x +
        branchRestart σ last ρ s (j a) (j b) c x u := by
  have he (p q) := branch_independent w σ last ρ s _ h p q c
    (splice (rowSet j) x u) u (fun i hi => by
      simp [splice, show i ∉ rowSet j from fun hm => hi (Finset.mem_union_right _ hm)])
  have hj (t) : splice (rowSet j) x u (j t) = x (j t) := by simp [splice,own_row]
  simp only [branchSignal,dissent,branchMatch,hj,he,hab,↓reduceIte,branchRestart,
    List.length_cons,pow_succ,pairContrast,together]
  by_cases hx : x (j a) = x (j b)
  · simp [hx,matching_pair]
    ring
  · simp [hx]
    ring

end SweepTracts
