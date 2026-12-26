module
public import AlignmentScores.Padding

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

open Filter Topology

private lemma tends_den (x : ℝ) : Tendsto (fun m : ℕ => (m:ℝ)+x) atTop atTop :=
  by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (a-x)] with n h
    linarith

lemma floor_ratio (c b k : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun m : ℕ => ((⌊c*(m:ℝ)⌋₊ : ℝ) + b) / ((m:ℝ)+k)) atTop (𝓝 c) := by
  have limit (a : ℝ) : Tendsto (fun m : ℕ => c + a / ((m:ℝ)+k)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).add ((tends_den k).const_div_atTop a)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (limit (b-c*k-1)) (limit (b-c*k))
  · filter_upwards [(tends_den k).eventually_gt_atTop 0] with m hm
    rw [add_div' _ _ _ (ne_of_gt hm),div_le_div_iff_of_pos_right hm]
    linarith [Nat.sub_one_lt_floor (c*(m:ℝ))]
  · filter_upwards [(tends_den k).eventually_gt_atTop 0] with m hm
    rw [add_div' _ _ _ (ne_of_gt hm),div_le_div_iff_of_pos_right hm]
    linarith [Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) m))]

section
variable {n : ℕ} (hn : 4 ≤ n) (c b : ℝ)

def mixture (m : ℕ) :=
  padding hn ⌊c*(m:ℝ)⌋₊ ⌊b*(m:ℝ)⌋₊ (m-(⌊c*(m:ℝ)⌋₊ + ⌊b*(m:ℝ)⌋₊))

variable (hc : 0 ≤ c) (hb : 0 ≤ b) (sum : c+b ≤ 1)

include hc hb sum in
private lemma allocate (m : ℕ) :
    ⌊c*(m:ℝ)⌋₊ + ⌊b*(m:ℝ)⌋₊ + (m-(⌊c*(m:ℝ)⌋₊ + ⌊b*(m:ℝ)⌋₊)) = m := by
  apply Nat.add_sub_of_le
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have h : (⌊c*(m:ℝ)⌋₊ : ℝ) + ⌊b*(m:ℝ)⌋₊ ≤ (m:ℝ) := by
    linarith [Nat.floor_le (mul_nonneg hb hm), Nat.floor_le (mul_nonneg hc hm),
      mul_le_mul_of_nonneg_right sum hm]
  exact_mod_cast h

include hc hb sum in
lemma mixture_properties (m : ℕ) :
    (mixture hn c b m).size = m+n ∧ (mixture hn c b m).width = m+2*n ∧
    Neutral (mixture hn c b m).original m n ∧ Neutral (mixture hn c b m).output m (2*n) := by
  unfold mixture
  have a := padding_dims hn ⌊c*(m:ℝ)⌋₊ ⌊b*(m:ℝ)⌋₊ (m-(⌊c*(m:ℝ)⌋₊ + ⌊b*(m:ℝ)⌋₊))
  have h := padding_neutral hn ⌊c*(m:ℝ)⌋₊ ⌊b*(m:ℝ)⌋₊ (m-(⌊c*(m:ℝ)⌋₊ + ⌊b*(m:ℝ)⌋₊))
  rw [allocate c b hc hb sum] at a h
  exact ⟨a.1,a.2,h⟩

include hc hb sum in
lemma mixture_limits (A : Block n) :
    let B := fun m => (mixture hn c b m).join A
    Tendsto (fun m => colScore (B m).align) atTop (𝓝 c) ∧
    Tendsto (fun m => pairRecall (B m).align) atTop (𝓝 (c+b*(((n:ℝ)-2)/n))) ∧
    Tendsto (fun m => pairPrecision (B m).align) atTop (𝓝 (c+b*(((n:ℝ)-2)/n))) := by
  intro B
  let k := (n:ℝ)+A.size
  let D : ℝ := (PairIndex n).card
  have dp : 0 < D := by unfold D; exact_mod_cast pair_count_pos (n:=n) (by omega)
  have size (m : ℕ) : ((B m).size : ℝ) = (m:ℝ)+k := by
    simp [B,(mixture_properties hn c b hc hb sum m).1,k,add_assoc]
  have counts (m : ℕ) := padding_scores hn ⌊c*(m:ℝ)⌋₊ ⌊b*(m:ℝ)⌋₊ (m-(⌊c*(m:ℝ)⌋₊ + ⌊b*(m:ℝ)⌋₊))
  have rc : Tendsto (fun m => pairRecall (B m).align) atTop (𝓝 (c+b*(((n:ℝ)-2)/n))) := by
    apply ((floor_ratio c (A.pairs/D) k hc).add
      ((floor_ratio b 1 k hb).mul_const (((n:ℝ)-2)/n))).congr'
    filter_upwards [(tends_den k).eventually_gt_atTop 0] with m hm
    rw [Block.pairrecall,size]
    change _ = ((mixture hn c b m).join A).pairs / ((_ + k)*D)
    rw [Block.pairs_join,mixture,(counts m).2]
    change _ = ((_ + _)*D+_) / ((_+k)*D)
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
    ring
  refine ⟨?_,rc,?_⟩
  · apply (floor_ratio c A.full k hc).congr'
    filter_upwards with m
    rw [Block.colscore,size]
    change _ = ((mixture hn c b m).join A).full / _
    rw [Block.full_join,mixture,(counts m).1]
  · let delta : ℝ := ((2*n + A.width - (n+A.size) : ℕ) : ℝ)
    have top := (tends_den k).const_div_atTop delta
    have bound (m : ℕ) :
        pairRecall (B m).align ≤ pairPrecision (B m).align ∧
        pairPrecision (B m).align ≤ pairRecall (B m).align + delta / ((m:ℝ)+k) := by
      have width : (B m).width - (B m).size = 2*n+A.width-(n+A.size) := by
        simp only [B,Block.width_join,(mixture_properties hn c b hc hb sum m).1,
          (mixture_properties hn c b hc hb sum m).2.1]
        omega
      have pos : 0 < (B m).size := by
        rw [show (B m).size = m+n+A.size from by simp [B,(mixture_properties hn c b hc hb sum m).1]]
        omega
      have h := precision_width (B m).align pos (by omega)
      change _ ∧ _ ≤ (((B m).width - (B m).size : ℕ) : ℝ) / (B m).size at h
      rw [width,size] at h
      exact ⟨sub_nonneg.mp h.1,by rw [add_comm];exact sub_le_iff_le_add.mp h.2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' rc (by simpa using rc.add top)
      (Eventually.of_forall (fun m => (bound m).1)) (Eventually.of_forall (fun m => (bound m).2))
end

end AlignmentScoresProof
