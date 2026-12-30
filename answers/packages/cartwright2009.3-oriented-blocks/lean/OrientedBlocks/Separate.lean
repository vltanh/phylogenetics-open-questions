module

public import OrientedBlocks.Identify

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {b c : Parameters} {J k : ℕ} {z : ℝ}

private theorem margin_split (hb : valid b) (hs : separated b J) (i : Fin 2)
    (hk : k ≤ J) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    margin b i z = (1-b.p i)*(1-b.u i) +
      (∑ j ∈ range k, ((1-b.p i)*b.u i*b.insertion j)*z^j) +
      ((1-b.p i)*b.u i*tailPgf b.insertion k z +
        b.p i*tailPgf b.deletion (k+1) z*z*insertPgf b i z)*z^k := by
  have hd := leading hb.2.1.1 (m := k+1) (fun j hj => hs.1 j (by omega)) hz
  rw [margin,hd,pow_succ]
  have eq : ∑ j ∈ range k, ((1-b.p i)*b.u i*b.insertion j)*z^j =
      (1-b.p i)*b.u i * (∑ j ∈ range k, b.insertion j * z^j) := by
    simp_rw [Finset.mul_sum,mul_assoc]
  rw [eq,insertPgf,pgf_split hb.2.2.1 k hz]
  ring

private theorem margin_limit (hb : valid b) (i : Fin 2) (k : ℕ) :
    Tendsto (fun z => (1-b.p i)*b.u i*tailPgf b.insertion k z +
      b.p i*tailPgf b.deletion (k+1) z*z*insertPgf b i z) (𝓝[>] 0)
      (𝓝 ((1-b.p i)*b.u i*b.insertion k)) := by
  have hi : Tendsto (insertPgf b i) (𝓝[>] 0) (𝓝 (1-b.u i + b.u i*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (pgf_right_zero hb.2.2))
  simpa using ((tendsto_const_nhds (x := (1-b.p i)*b.u i)).mul
    (tail_limit hb.2.2.1 k)).add ((((tendsto_const_nhds (x := b.p i)).mul
    (tail_limit hb.2.1.1 (k+1))).mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul hi)

theorem low_insertion (hb : valid b) (hc : valid c) (h : sameKernel b c)
    (hs : separated b J) (hs' : separated c J) (i : Fin 2) (k : ℕ) :
    (1-b.p i)*b.u i*b.insertion k = (1-c.p i)*c.u i*c.insertion k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge J k with hk | hk
    · simp [hs.2 _ hk,hs'.2 _ hk]
    apply tendsto_nhds_unique_of_eventuallyEq (margin_limit hb i k) (margin_limit hc i k)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
    have hz' := Set.Ioo_subset_Icc_self hz
    have e := margin_eq hb hc h i hz'
    have eq : ∑ j ∈ range k, ((1-b.p i)*b.u i*b.insertion j)*z^j =
        ∑ j ∈ range k, ((1-c.p i)*c.u i*c.insertion j)*z^j :=
      sum_congr rfl fun j hj => by rw [ih _ (mem_range.mp hj)]
    rw [margin_split hb hs i hk hz',margin_split hc hs' i hk hz',
      constant_margin hb hc h,eq] at e
    exact mul_right_cancel₀ (pow_pos hz.1 k).ne' (add_left_cancel e)

/-- `prop:separated` A support cutoff permits equal survivals and deterministic deletion lengths. -/
theorem support_separated_identifiability (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (J : ℕ) (hJ : 1 ≤ J) (hsep : separated b J) (hsep' : separated c J)
    (heq : sameLengthPgf count b c) : b = c := by
  have _ := hJ
  have h := recover_kernel count hc hcount b c hb hc' heq
  have hl := low_insertion hb hc' h hsep hsep'
  have hp : b.p = c.p := by
    funext i
    have e : ∑' k, (1-b.p i)*b.u i*b.insertion k = ∑' k, (1-c.p i)*c.u i*c.insertion k :=
      tsum_congr (hl i)
    rw [tsum_mul_left,tsum_mul_left,hb.2.2.1.2.2,hc'.2.2.1.2.2] at e
    linarith [constant_margin hb hc' h i]
  have hu := same_u hb hc' h hp
  have hi : b.insertion = c.insertion := by
    funext k
    have e := hl 0 k
    rw [←hp,←hu] at e
    exact mul_left_cancel₀ (mul_pos (sub_pos.mpr (hb.1 0).2.1) (hb.1 0).2.2.1).ne' e
  refine same_parameters hp hu (pgf_unique _ _ hb.2.1.1 hc'.2.1.1 ?_) hi
  intro z hz
  have hz' := Set.Ioo_subset_Icc_self hz
  have e := margin_eq hb hc' h 0 hz'
  simp only [margin,insertPgf,←hp,←hu,←hi] at e
  exact mul_left_cancel₀ (hb.1 0).1.ne' (add_left_cancel
    (mul_right_cancel₀ (insert_range hb 0 hz').1.ne' e))
end OrientedBlocks
