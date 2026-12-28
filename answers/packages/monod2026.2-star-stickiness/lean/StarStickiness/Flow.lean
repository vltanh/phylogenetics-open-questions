module

public import StarStickiness.Margins
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I E X : Type*} [Fintype I] [Fintype E]

def divergences (weight : I → ℝ) (data : I → E → ℝ) : Set (E → ℝ) :=
  {v | ∃ a b : I → E → ℝ,
    (∀ i e, 0 ≤ a i e ∧ 0 ≤ b i e) ∧
    (∀ i e, e ∉ MinimumSet (data i) → a i e = 0) ∧
    (∀ i e, e ∉ MaximumSet (data i) → b i e = 0) ∧
    (∀ i, (∑ e, a i e) = weight i * Radius (data i)) ∧
    (∀ i, (∑ e, b i e) = weight i * Radius (data i)) ∧
    ∀ e, (∑ i, a i e) - (∑ i, b i e) = v e}

theorem divergence_convex (weight : I → ℝ) (data : I → E → ℝ) :
    Convex ℝ (divergences weight data) := by
  rintro x ⟨a,b,hn,ha,hb,hs,ht,hx⟩ y ⟨c,d,hp,hc,hd,hu,hv,hy⟩ l r hl hr hlr
  refine ⟨fun i e => l * a i e + r * c i e,fun i e => l * b i e + r * d i e,
    fun i e => ⟨add_nonneg (mul_nonneg hl (hn i e).1) (mul_nonneg hr (hp i e).1),
      add_nonneg (mul_nonneg hl (hn i e).2) (mul_nonneg hr (hp i e).2)⟩,
    fun i e h => by simp [ha i e h,hc i e h], fun i e h => by simp [hb i e h,hd i e h],
    ?_,?_,?_⟩
  · intro i
    rw [sum_add_distrib,← mul_sum,← mul_sum,hs,hu,← add_mul,hlr,one_mul]
  · intro i
    rw [sum_add_distrib,← mul_sum,← mul_sum,ht,hv,← add_mul,hlr,one_mul]
  intro e
  simp only [sum_add_distrib,← mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hx,← hy]
  ring

theorem zero_divergence (weight : I → ℝ) (data : I → E → ℝ) :
    (0 : E → ℝ) ∈ divergences weight data ↔ PositiveAllocation weight data := by
  simp [divergences,PositiveAllocation,sub_eq_zero]

variable [DecidableEq E]

def vertex (weight : I → ℝ) (data : I → E → ℝ) (p : (I → E) × (I → E)) : E → ℝ :=
  ∑ i, (weight i * Radius (data i)) •
    ((Pi.single (p.1 i) 1 : E → ℝ) - Pi.single (p.2 i) 1)

def states (data : I → E → ℝ) : Set ((I → E) × (I → E)) :=
  {p | ∀ i, p.1 i ∈ MinimumSet (data i) ∧ p.2 i ∈ MaximumSet (data i)}

variable [Nonempty E]

theorem vertex_feasible (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    vertex weight data '' states data ⊆ divergences weight data := by
  rintro _ ⟨p,hp,rfl⟩
  let R := fun i => weight i * Radius (data i)
  have hn (i) : 0 ≤ R i := mul_nonneg (hw i) (radius_nn _)
  refine ⟨fun i e => if e = p.1 i then R i else 0,fun i e => if e = p.2 i then R i else 0,
    ?_,?_,?_,?_,?_,?_⟩
  · intro i e
    dsimp only
    constructor <;> split <;> first | exact hn _ | exact le_rfl
  · intro i e h
    dsimp only
    exact ite_eq_right (fun he : e = p.1 i => h (he ▸ (hp i).1))
  · intro i e h
    dsimp only
    exact ite_eq_right (fun he : e = p.2 i => h (he ▸ (hp i).2))
  · intro i
    simp [R]
  · intro i
    simp [R]
  intro e
  rw [← sum_sub_distrib,vertex,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [R,Pi.smul_apply,Pi.sub_apply,Pi.single_apply,smul_eq_mul]
  split_ifs <;> ring

theorem allocation_from_linear (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (h : ∀ u, 0 ≤ linearTerm weight data u) :
    PositiveAllocation weight data := by
  let S := vertex weight data '' states data
  have hf : S.Finite := (Set.toFinite (states data)).image _
  rw [← zero_divergence]
  apply convexHull_min (vertex_feasible _ _ hw) (divergence_convex weight data)
  by_contra hout
  obtain ⟨f,c,hfc,hzero⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (hf.isClosed_convexHull ℝ) hout
  let u : E → ℝ := fun e => f (Pi.single e 1)
  let p : (I → E) × (I → E) := (fun i => highMin (data i) u,fun i => lowMax (data i) u)
  have hp : p ∈ states data := fun i => ⟨(high_spec _ _).1,(low_spec _ _).1⟩
  have hneg := hfc _ (subset_convexHull ℝ S (show vertex weight data p ∈ S from ⟨p,hp,rfl⟩))
  have hval : f (vertex weight data p) = linearTerm weight data u := by
    simp only [vertex,map_sum,map_smul,map_sub,smul_eq_mul]
    rfl
  rw [map_zero] at hzero
  exact (h u).not_gt (hval.symm.trans_lt (hneg.trans hzero))

theorem linear_from_allocation (weight : I → ℝ) (data : I → E → ℝ)
    (h : PositiveAllocation weight data) (u : E → ℝ) : 0 ≤ linearTerm weight data u := by
  obtain ⟨a,b,hn,ha,hb,hs,ht,he⟩ := h
  have hbound (i : I) : (∑ e, (a i e - b i e) * u e) ≤
      weight i * Radius (data i) * contrast (data i) u := by
    unfold contrast
    rw [mul_sub,← hs i]
    conv_rhs =>
      rhs
      rw [hs i,← ht i]
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    apply sum_le_sum
    intro e _
    rw [sub_mul]
    apply sub_le_sub
    · by_cases hm : e ∈ MinimumSet (data i)
      · exact mul_le_mul_of_nonneg_left ((high_spec _ _).2 _ hm) (hn i e).1
      simp [ha i e hm]
    by_cases hm : e ∈ MaximumSet (data i)
    · exact mul_le_mul_of_nonneg_left ((low_spec _ _).2 _ hm) (hn i e).2
    simp [hb i e hm]
  apply le_trans _ (sum_le_sum (fun i (_ : i ∈ univ) => hbound i))
  rw [sum_comm]
  simp only [← sum_mul,sum_sub_distrib,he,sub_self,zero_mul,sum_const_zero,le_refl]

theorem allocation_ambient (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∀ u, SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      PositiveAllocation weight data := by
  constructor
  · intro h
    apply allocation_from_linear _ _ hw
    intro u
    have hc := (Proofs.ambient_star_cut_criterion _ _ hw).mp h
    simpa using ambient_linear weight data 0 (fun w _ _ => hc w) u
  intro h u
  linarith [linear_from_allocation _ _ h u,loss_support weight data hw u,rem_nonneg weight data hw u]

variable [Fintype X] [DecidableEq X]

theorem Proofs.optimal_star_iff_balanced_allocation
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      PositiveAllocation weight data := by
  have := inhabited_pairs hn
  rw [rooted_ambient hn weight data hw hu,allocation_ambient weight data hw]

end StarStickinessDraft
