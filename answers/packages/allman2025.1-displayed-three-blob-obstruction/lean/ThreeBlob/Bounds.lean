module

public import ThreeBlob.SampleDefs
public import ThreeBlob.Identification

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

open MeasureTheory Filter Topology

variable {Ω : Type*} [Fintype Ω]

/-- `lem:sample` The probability of missing an event is a power of its complement. -/
theorem avoid_sum {w : Ω → ℝ} (hw : ∑ x, w x = 1) (A : Ω → Prop) (m : ℕ) :
    (∑ ω : Fin m → Ω, avoiding w A ω) = (1 - mass w A)^m := by
  let F := fun (_ : Fin m) (s : Ω) => if A s then (0 : ℝ) else w s
  have he (i : Fin m) : ∑ s, F i s = 1 - mass w A := by
    rw [eq_sub_iff_add_eq, mass,← sum_add_distrib,← hw]
    exact sum_congr rfl (fun s _ => by by_cases hs : A s <;> simp [F,hs])
  change (∑ ω : Fin m → Ω, ∏ i, F i (ω i)) = _
  rw [← Fintype.prod_sum (κ := fun _ => Ω) F]
  simp [he]

omit [Fintype Ω] in
theorem avoid_nonneg {w : Ω → ℝ} (hp : ∀ s, 0 < w s) (A : Ω → Prop)
    {m : ℕ} (ω : Fin m → Ω) : 0 ≤ avoiding w A ω :=
  prod_nonneg (fun _ _ => by split; exact le_rfl; exact (hp _).le)

omit [Fintype Ω] in
theorem avoid_eq {w : Ω → ℝ} {A : Ω → Prop} {m : ℕ} {ω : Fin m → Ω}
    (h : ∀ a, ¬ A (ω a)) : avoiding w A ω = ∏ i, w (ω i) :=
  prod_congr rfl fun i _ => ite_eq_right (h i)

variable [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}

/-- `lem:sample` The total error is bounded by the sum of missing-atom probabilities. -/
theorem coupon_bound (hp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1) (hl : N.Separated l)
    (m : ℕ) : N.failure l w m ≤ N.coupons l w m := by
  let f := N.observations l
  let D := univ.image f
  let A := fun (d : Triplet) (s : V → Bool) => f s = d
  have hlaw (d) : N.law l w d = mass w (A d) := by
    unfold law mass
    refine sum_congr rfl fun s _ => ?_
    by_cases he : N.observations l s = d <;> simp [A,f,he]
  have hu : N.coupons l w m = ∑ d ∈ D, ∑ ω : Fin m → V → Bool, avoiding w (A d) ω :=
    sum_congr rfl fun d _ => by rw [hlaw,avoid_sum hw]
  rw [hu,sum_comm,failure]
  refine sum_le_sum fun ω _ => ?_
  split
  · exact sum_nonneg (fun d _ => avoid_nonneg hp (A d) ω)
  next hbad =>
    have hm : ∃ d ∈ D, ∀ a, ¬A d (ω a) := by
      by_contra! h
      have he : Set.range (N.observations l ∘ ω) = N.support l w := by
        rw [N.support_range hp]
        apply Set.Subset.antisymm
        · rintro _ ⟨a,rfl⟩
          exact ⟨ω a,rfl⟩
        rintro _ ⟨s,rfl⟩
        obtain ⟨a,ha⟩ := h (f s) (mem_image_of_mem f (mem_univ _))
        exact ⟨a,ha⟩
      rw [he] at hbad
      exact hbad (N.detects hp hl)
    obtain ⟨d,hd,h⟩ := hm
    rw [← avoid_eq (w := w) h]
    exact single_le_sum (f := fun d => avoiding w (A d) ω)
      (fun d _ => avoid_nonneg hp _ _) hd

/-- `lem:sample` On a nontrivial network, seeing incompatible arm values suffices. -/
theorem witness_bound {e : E} (hp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (hl : N.Separated l) (hn : ¬ N.Star) (he : N.TreeArc e) (hij : i ≠ j)
    (m : ℕ) :
    N.failure l w m ≤ (1 - mass w (fun s => N.arm s i e))^m +
      (1 - mass w (fun s => N.arm s j e))^m := by
  let A := fun s => N.arm s i e
  let B := fun s => N.arm s j e
  rw [← avoid_sum hw A m,← avoid_sum hw B m,← sum_add_distrib,failure]
  refine sum_le_sum fun ω _ => ?_
  have ha := avoid_nonneg hp A ω
  have hb := avoid_nonneg hp B ω
  split
  · exact add_nonneg ha hb
  next hbad =>
    by_cases hx : ∀ a, ¬ A (ω a)
    · rw [avoid_eq hx]
      exact le_add_of_nonneg_right hb
    by_cases hy : ∀ a, ¬ B (ω a)
    · rw [avoid_eq hy]
      exact le_add_of_nonneg_left ha
    push Not at hx hy
    obtain ⟨a,ha'⟩ := hx
    obtain ⟨b,hb'⟩ := hy
    exfalso
    apply hbad
    refine iff_of_false ?_ hn
    intro hr
    obtain ⟨_,⟨c,rfl⟩,hi,hj⟩ := hr i j hij _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    simp only [Function.comp_apply,observable] at hi hj
    exact arm_disjoint hij (hl e he _ _ _ hi.symm ha') (hl e he _ _ _ hj.symm hb')

/-- `thm:sample` The support classifier has vanishing error probability. -/
theorem support_consistent (hp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (hl : N.Separated l) : Tendsto (N.failure l w) atTop (𝓝 0) := by
  have hc : Tendsto (N.coupons l w) atTop (𝓝 0) := by
    have h₁ (d : Triplet) (hd : d ∈ univ.image (N.observations l)) :
        Tendsto (fun m : ℕ => (1-N.law l w d)^m) atTop (𝓝 (0 : ℝ)) := by
      obtain ⟨s,_,rfl⟩ := mem_image.mp hd
      have hn : N.law l w (N.observations l s) ≤ 1 := by
        rw [law,← hw]
        apply sum_le_sum
        intro t _
        split
        · exact le_rfl
        exact (hp _).le
      have hpos : 0 < N.law l w (N.observations l s) := by
        change _ ∈ N.support l w
        rw [support_range N hp]
        exact ⟨s,rfl⟩
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hn) (by linarith)
    unfold coupons
    simpa using tendsto_finsetSum _ h₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc _
    (fun m => coupon_bound hp hw hl m)
  intro m
  apply sum_nonneg
  intro ω _
  split
  · exact le_rfl
  exact prod_nonneg fun _ _ => (hp _).le

end Network

end ThreeBlob
