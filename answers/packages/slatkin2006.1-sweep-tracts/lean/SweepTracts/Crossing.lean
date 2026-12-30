module

public import SweepTracts.Mixture
public import SweepTracts.Marker

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

omit [Fintype I] [DecidableEq A] [DecidableEq I] in
theorem neutral_matrices (v : I → A → ℝ) (r : List (A → I))
    (h : ∀ j ∈ r, ∀ a b, v (j a) b = uniformCell A) :
    matrices v r = List.replicate r.length (neutralRow A) := by
  induction r with
  | nil => rfl
  | cons j r ih =>
    have hj : (fun a b => v (j a) b) = neutralRow A := funext fun a =>
      funext (fun b => h j List.mem_cons_self _ _)
    unfold matrices at *
    rw [List.map_cons,List.length_cons,List.replicate_succ,hj,ih
      (fun k hk => h k (List.mem_cons_of_mem _ hk))]

omit [Fintype I] [DecidableEq I] in
theorem survival_concat (r s : List (A → A → ℝ)) (a b : A) (c : ℝ)
    (h : ∀ u v, stayApart s u v = if u = v then 0 else c) :
    stayApart (r ++ s) a b = stayApart r a b * c := by
  induction r generalizing a b with
  | nil => simp [h,stayApart]
  | cons j r ih =>
    simp only [List.cons_append,stayApart,ih]
    split
    · simp
    · simp [Finset.sum_mul,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem survival_prefix [Nonempty A] (n : ℕ) (s : List (A → A → ℝ)) (a b : A) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ u v, stayApart s u v ≤ c) :
    stayApart (List.replicate n (neutralRow A) ++ s) a b ≤ (nonmerge A)^n * c := by
  have h₀ : ∀ u, stayApart s u u = 0 := by intro u; cases s <;> simp [stayApart]
  have h' (r : List (A → A → ℝ)) (hr : ∀ P ∈ r, ∀ u v, 0 ≤ P u v) (i j : A) :
      stayApart (r ++ s) i j ≤ stayApart r i j * c := by
    induction r generalizing i j with
    | nil =>
      by_cases he : i = j
      · simp [he,h₀,stayApart]
      · simpa [stayApart,he] using h i j
    | cons P r ih =>
      rw [List.cons_append,stayApart,stayApart]
      split
      · simp
      · simp only [Finset.sum_mul]
        simp_rw [mul_assoc (_ * _) (stayApart r _ _) c]
        exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (ih (fun Q hQ => hr Q (List.mem_cons_of_mem _ hQ)) u v)
            (mul_nonneg (hr P List.mem_cons_self i u) (hr P List.mem_cons_self j v))
  have hn : ∀ P ∈ List.replicate n (neutralRow A), ∀ u v, 0 ≤ P u v := by
    intro P hP u v
    rw [(List.mem_replicate.mp hP).2]
    unfold neutralRow
    positivity
  refine le_trans (h' _ hn a b) ?_
  rw [neutral_survival]
  split
  · have hA : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hv : 0 ≤ nonmerge A := sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
    rw [zero_mul]
    exact mul_nonneg (pow_nonneg hv _) hc
  · exact le_rfl

variable (w : I → A → ℝ) (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
variable (S : Finset I) (r s z : List (A → I))
variable (h : branchValid w σ last ρ S (r ++ s ++ z))
variable (x : I → A) (t : ℝ)

include h in
omit [Fintype I] in
theorem crossing_matrices :
    matrices (crossing w s x t) (r ++ s ++ z) =
      List.replicate r.length (neutralRow A) ++ s.map (markerRow t x) ++
        List.replicate z.length (neutralRow A) := by
  obtain ⟨h₁,h₂,_⟩ := separated_parts w σ last ρ S r s z h
  have hn (p : List (A → I)) (hp : Disjoint (spaces p) (spaces s)) (hp' : ∀ j ∈ p, j ∈ r++s++z) :
      matrices (crossing w s x t) p = List.replicate p.length (neutralRow A) := by
    apply neutral_matrices
    intro j hj a b
    have he : j a ∉ spaces s := Finset.disjoint_left.mp hp (spaces_mem _ j hj a)
    rw [crossing_neutral w s x t _ he]
    exact branch_uniform w σ last ρ S _ h _ (spaces_mem _ j (hp' _ hj) a) b
  have hs : matrices (crossing w s x t) s = s.map (markerRow t x) := by
    apply List.map_congr_left
    intro j hj
    ext a b
    have he := spaces_mem (r++s++z) j (by simp [hj]) a
    simp only [crossing, blend, pin, spaces_mem _ _ hj _, ↓reduceIte,
      branch_uniform w σ last ρ S _ h _ he, markerRow, uniformCell]
    split <;> ring
  have he (l l' : List (A → I)) : matrices (crossing w s x t) (l ++ l') =
      matrices (crossing w s x t) l ++ matrices (crossing w s x t) l' := by simp [matrices]
  rw [he,he,hn _ h₁ (by intro j hj; simp [hj]),hs,hn _ h₂ (by intro j hj; simp [hj])]

include h in
theorem crossing_tree [Nontrivial A] (pick : (I → A) → A × A × A) (hp : terminal w S pick) :
    terminal (crossing w s x t) S pick ∧ branchFree (crossing w s x t) σ last ρ S (r++s++z) := by
  have hs : spaces s ⊆ spaces (r++s++z) := by
    rw [spaces_append, spaces_append]
    exact fun _ hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  refine ⟨⟨hp.1,fun y hy => hp.2 y ?_⟩,branch_replace w σ last ρ _ S _ h
    (fun i hi => crossing_neutral _ _ _ _ _ (fun hm => hi (hs hm)))⟩
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  by_cases hi : i ∈ spaces s
  · rw [branch_uniform w σ last ρ S _ h _ (hs hi)]
    exact (cell_range A).1.ne'
  · rw [← crossing_neutral w s x t i hi]
    exact Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)

end SweepTracts
