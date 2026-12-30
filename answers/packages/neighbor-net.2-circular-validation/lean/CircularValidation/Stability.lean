module

public import CircularValidation.Tests

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


lemma within_dist (h : within ε o d) (b : 0 ≤ ε) : dist o d ≤ ε :=
  (dist_pi_le_iff b).mpr fun i => (dist_pi_le_iff b).mpr fun j =>
    (Real.dist_eq _ _).trans_le (h i j)

lemma fourPoint.reindex (h : fourPoint d) (σ : Order n) : fourPoint (inOrder σ d) := by
  intro t b
  exact h (rekey σ t) (List.Nodup.map σ.injective b)

lemma fourPoint.back {σ : Order n} (h : fourPoint (inOrder σ d)) : fourPoint d := by
  have y := h.reindex σ.symm
  have e : inOrder σ.symm (inOrder σ d) = d := by funext i j; simp [inOrder]
  rwa [e] at y

lemma forced (g : ¬fourPoint d) (h : circular d) :
    ∃ p ∈ chords n, ∃ q ∈ chords n, crossing p q ∧
      0 < min (coefficient d p) (coefficient d q) := by
  obtain ⟨w,t,rfl⟩ := h
  unfold fourPoint at g
  push Not at g
  obtain ⟨_,_,e⟩ := g
  obtain ⟨p,a,q,b,c,j,k⟩ := crossing_from_gap t e
  exact ⟨_,a,_,b,c,by rw [coefficient_rec _ a,coefficient_rec _ b];exact lt_min j k⟩

lemma common {α : Type} [Fintype α] (P : α → ℝ → Prop)
    (h : ∀ x, ∃ r > 0, ∀ t, 0 < t → t ≤ r → P x t) : ∃ t > 0, ∀ x, P x t := by
  choose f u v using h
  by_cases t : (univ : Finset α).Nonempty
  · obtain ⟨x,_,k⟩ := univ.exists_min_image f t
    exact ⟨f x,u x,fun y => v _ _ (u _) (k y (mem_univ _))⟩
  · exact ⟨1,zero_lt_one,fun y => (t ⟨y,mem_univ _⟩).elim⟩

/-- `lem:stable` Finite closed run regions transfer exact compatibility to a neighborhood. -/
theorem Proof.stable_circular_order {n : ℕ} {History : Type} [Fintype History]
    (d : Distance n) (decisionRegion : History → Set (Distance n))
    (order : History → Order n)
    (hclosed : ∀ h, IsClosed (decisionRegion h))
    (hcorrect : ∀ h, d ∈ decisionRegion h → circular (inOrder (order h) d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ h,
      observed ∈ decisionRegion h → circular (inOrder (order h) d) := by
  let T := univ.filter (fun i => ¬ circular (inOrder (order i) d))
  have k : IsClosed (⋃ i ∈ T, decisionRegion i) := isClosed_biUnion_finset (fun i _ => hclosed i)
  have y : d ∈ (⋃ i ∈ T, decisionRegion i)ᶜ := by
    intro e
    obtain ⟨i,t⟩ := Set.mem_iUnion.mp e
    obtain ⟨j,g⟩ := Set.mem_iUnion.mp t
    exact (mem_filter.mp j).2 (hcorrect i g)
  obtain ⟨r,g,b⟩ := Metric.isOpen_iff.mp k.isOpen_compl d y
  refine ⟨r/2,by linarith,?_⟩
  intro o e i j
  by_contra f
  exact b (Metric.mem_ball.mpr ((within_dist e (by linarith)).trans_lt (by linarith)))
    (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_univ _,f⟩,j⟩⟩)

/-- `thm:radius` Every compatible order detects a fixed violation in a uniform neighborhood. -/
theorem Proof.circular_consistency_radius {n : ℕ} (_hn : 4 ≤ n)
    (d : Distance n) (hnotTree : ¬ fourPoint d)
    (_hc : ∃ σ : Order n, circular (inOrder σ d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ σ : Order n,
      circular (inOrder σ d) → ∀ p q,
      strongestPair (coefficient (inOrder σ observed)) p q →
      4 * ε < gap (inOrder σ observed) (witness p q) := by
  let P (σ : Order n) (ε : ℝ) := ∀ observed, within ε observed d →
    circular (inOrder σ d) → ∀ p q, strongestPair (coefficient (inOrder σ observed)) p q →
      4*ε < gap (inOrder σ observed) (witness p q)
  suffices ∃ ε > 0, ∀ σ, P σ ε by
    obtain ⟨r,t,k⟩ := this
    exact ⟨r,t,fun o h σ => k σ o h⟩
  apply common
  intro σ
  by_cases a : circular (inOrder σ d)
  · obtain ⟨u,i,v,j,g,w⟩ := forced (fun t => hnotTree t.back) a
    refine ⟨min (coefficient (inOrder σ d) u) (coefficient (inOrder σ d) v)/9,by linarith,?_⟩
    intro z _ k observed e _ p q y
    exact Proof.selected_order_power _ _ _ (e.reindex σ) a p q u v y i j g (by linarith)
  exact ⟨1,zero_lt_one,fun _ _ _ _ _ b => (a b).elim⟩

end
end CircularValidation
