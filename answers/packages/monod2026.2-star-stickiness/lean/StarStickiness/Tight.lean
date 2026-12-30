module

public import StarStickiness.Hull
public import StarStickiness.Orbit

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I E X : Type*} [Fintype I] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]

def rowGap (p : E → ℝ) (s w : Finset E) : ℝ :=
  (∑ e ∈ w, p e) - (∑ e, p e) * bit (s ⊆ w)

theorem row_gap (p : E → ℝ) (s w : Finset E)
    (hp : ∀ e, 0 ≤ p e) (hs : ∀ e, e ∉ s → p e = 0) :
    0 ≤ rowGap p s w ∧ (rowGap p s w = 0 ↔ ∀ e ∈ w, 0 < p e → s ⊆ w) := by
  unfold rowGap
  rw [bit_eq]
  by_cases h : s ⊆ w
  · have hz : (∑ e ∈ wᶜ, p e) = 0 := sum_eq_zero fun e he => hs e fun he' => mem_compl.mp he (h he')
    have h' := sum_add_sum_compl w p
    rw [hz,add_zero] at h'
    simp [h,h']
  rw [ite_eq_right h,mul_zero,sub_zero]
  refine ⟨sum_nonneg (fun e _ => hp e),?_⟩
  rw [sum_eq_zero_iff_of_nonneg (fun e _ => hp e)]
  constructor
  · exact fun hz e he hpos => False.elim (hpos.ne' (hz e he))
  exact fun hw e he => (not_lt.mp (fun hpos => h (hw e he hpos))).antisymm (hp e)

theorem missed (s w : Finset E) : bit (s ∩ w).Nonempty = 1 - bit (s ⊆ wᶜ) := by
  simp only [bit_eq,subset_compl_iff_disjoint_right,disjoint_iff_inter_eq_empty,
    ← not_nonempty_iff_eq_empty]
  split_ifs <;> simp

theorem balanced_gap {weight : I → ℝ} {data a b : I → E → ℝ} (h : Balanced weight data a b)
    (w : Finset E) :
    SampleSlope weight data w = ∑ i,
      (rowGap (a i) (MinimumSet (data i)) w + rowGap (b i) (MaximumSet (data i)) wᶜ) := by
  have hrow (i : I) :
      rowGap (a i) (MinimumSet (data i)) w + rowGap (b i) (MaximumSet (data i)) wᶜ =
      weight i * Radius (data i) * RayDifference (data i) w +
        ((∑ e ∈ w, a i e) - ∑ e ∈ w, b i e) := by
    have hb := sum_add_sum_compl w (b i)
    rw [h.massB] at hb
    have hd : RayDifference (data i) w =
        bit (MaximumSet (data i) ∩ w).Nonempty - bit (MinimumSet (data i) ⊆ w) := by
      rw [bit_eq,bit_eq,RayDifference]
    rw [rowGap,rowGap,h.massA,h.massB,hd,missed]
    linarith
  simp_rw [hrow,sum_add_distrib,sum_sub_distrib]
  have he : (∑ i, ∑ e ∈ w, a i e) = ∑ i, ∑ e ∈ w, b i e := by
    rw [sum_comm,sum_comm (s := univ) (t := w)]
    simp only [h.balance]
  rw [he,sub_self,add_zero]
  rfl

theorem Proofs.tight_cut {weight : I → ℝ} {data a b : I → E → ℝ} (h : Balanced weight data a b)
    (w : Finset E) :
    0 ≤ SampleSlope weight data w ∧
      (SampleSlope weight data w = 0 ↔ closedUnder (tightArcs data a b) w) := by
  have ha (i : I) := row_gap (a i) (MinimumSet (data i)) w
    (fun e => (h.nonneg i e).1) (h.low i)
  have hb (i : I) := row_gap (b i) (MaximumSet (data i)) wᶜ
    (fun e => (h.nonneg i e).2) (h.high i)
  have hp (i : I) := add_nonneg (ha i).1 (hb i).1
  rw [balanced_gap h]
  refine ⟨sum_nonneg fun i _ => hp i,?_⟩
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => hp i)]
  constructor
  · rintro hz e he f ⟨i,hr⟩
    have hh := hz i (mem_univ _)
    rcases hr with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact (ha i).2.mp (by linarith [(ha i).1,(hb i).1]) e he h1 h2
    by_contra hf
    exact mem_compl.mp ((hb i).2.mp (by linarith [(ha i).1,(hb i).1])
      f (mem_compl.mpr hf) h2 h1) he
  intro hc i _
  have h1 := (ha i).2.mpr fun e he hpos f hf => hc e he f ⟨i,Or.inl ⟨hpos,hf⟩⟩
  have h2 := (hb i).2.mpr fun f hf hpos e he =>
    mem_compl.mpr fun he' => mem_compl.mp hf (hc e he' f ⟨i,Or.inr ⟨he,hpos⟩⟩)
  rw [h1,h2,add_zero]

theorem Proofs.strict_test (weight : I → ℝ) (data a b : I → LeafPair X → ℝ)
    (h : Balanced weight data a b) (z : LeafPair X → ℝ) :
    (∀ w, active z w → w.Nonempty → w ≠ univ → 0 < SampleSlope weight data w) ↔
      ∀ e, hull z (tightArcs data a b) {e} = univ := by
  have hs := seed_test z (tightArcs data a b)
  constructor
  · intro hc e
    by_contra he
    obtain ⟨w,ha,hw,hf,ht⟩ := hs.mpr ⟨e,he⟩
    exact (hc w ha hw hf).ne' ((Proofs.tight_cut h w).2.mpr ht)
  intro hx w ha hw hf
  exact lt_of_le_of_ne (Proofs.tight_cut h w).1 fun h' => by
    obtain ⟨e,he⟩ := hs.mp ⟨w,ha,hw,hf,(Proofs.tight_cut h w).2.mp h'.symm⟩
    exact he (hx _)

theorem negative_iff (y : E → ℝ) (w : Finset E) :
    RayDifference y w < 0 ↔ MinimumSet y ⊆ w ∧ ¬(MaximumSet y ∩ w).Nonempty := by
  unfold RayDifference
  split_ifs <;> simp_all

theorem weighted_negative (r : ℝ) (hr : 0 ≤ r) (y : E → ℝ) (w : Finset E) :
    r * RayDifference y w < 0 ↔
      0 < r ∧ MinimumSet y ⊆ w ∧ ¬(MaximumSet y ∩ w).Nonempty := by
  rw [← negative_iff,mul_neg_iff]
  simp [not_lt.mpr hr]

theorem Proofs.persistent_test (weight : I → ℝ) (data a b : I → LeafPair X → ℝ)
    (h : Balanced weight data a b) (z : LeafPair X → ℝ) :
    (∀ w, active z w → 0 < SampleSlope weight data w ∨
      ∀ i, weight i * Radius (data i) * RayDifference (data i) w = 0) ↔
      ∀ i, 0 < weight i * Radius (data i) →
        (MaximumSet (data i) ∩ hull z (tightArcs data a b) (MinimumSet (data i))).Nonempty := by
  have hr (i : I) : 0 ≤ weight i * Radius (data i) := by
    rw [← h.massA]
    exact sum_nonneg fun e _ => (h.nonneg i e).1
  constructor
  · intro hp i hi'
    let w := hull z (tightArcs data a b) (MinimumSet (data i))
    obtain ⟨hs,ha,hc⟩ := hull_spec z (tightArcs data a b) (MinimumSet (data i))
    have hz := (Proofs.tight_cut h w).2.mpr hc
    have h0 := (hp _ ha).resolve_left (not_lt.mpr hz.le)
    exact by_contra fun hn => (weighted_negative _ (hr i) _ w).mpr ⟨hi',hs,hn⟩ |>.ne (h0 i)
  intro hp w ha
  rcases (Proofs.tight_cut h w).1.eq_or_lt with hz|hs
  · right
    have hc := (Proofs.tight_cut h w).2.mp hz.symm
    have hn (i : I) : 0 ≤ weight i * Radius (data i) * RayDifference (data i) w := by
      by_contra! hneg
      obtain ⟨hi',ha',hmiss⟩ := (weighted_negative _ (hr i) _ w).mp hneg
      obtain ⟨e,he⟩ := hp i hi'
      exact hmiss ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).1,
        hull_minimal _ _ ha hc ha' (mem_inter.mp he).2⟩⟩
    exact fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz.symm i (mem_univ _)
  exact Or.inl hs

end StarStickinessDraft
