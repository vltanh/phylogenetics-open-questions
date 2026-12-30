module

public import Bicomb.LossBlocks
public import Bicomb.ShapeCongr

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
open Growth (pairs)
variable {p : Law} {x y s : Labels}

theorem expect_le (hp : ProbabilityLaw p) (hx : x.Nonempty)
    {f g : Hierarchy → ℝ} (hf : ∀ h, Binary x h → f h ≤ g h) :
    expect p x f ≤ expect p x g := by
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hb : Binary x h
  · exact mul_le_mul_of_nonneg_left (hf h hb) ((hp x hx).1 h)
  simp [(hp x hx).2.1 h hb]

theorem mean_congr (he : Exchangeable p) (hx : x.Nonempty)
    (hn : x.card = y.card) : meanCherries p x = meanCherries p y := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq x y hn
  rw [Finset.map_eq_image] at hσ
  change x.image σ = y at hσ
  subst y
  rw [meanCherries, meanCherries, expect_image he hx]
  simp only [cherries_image]

theorem mean_sample (he : Exchangeable p) (hs : SamplingConsistent p)
    (hne : s.Nonempty) (hsub : s ⊆ x) (heq : s.card = y.card) :
    expect p x (fun h => (cherries (restrictTree h s) : ℝ)) = meanCherries p y := by
  rw [sample_average hs hne hsub (fun h => (cherries h : ℝ))]
  exact mean_congr he hne heq

theorem mean_mono (hp : ProbabilityLaw p) (he : Exchangeable p) (hs : SamplingConsistent p)
    (hy : y.Nonempty) (hn : y.card ≤ x.card) : meanCherries p y ≤ meanCherries p x := by
  obtain ⟨s,hsub,eq⟩ := Finset.exists_subset_card_eq hn
  have hne := Finset.card_pos.mp (eq.symm ▸ Finset.card_pos.mpr hy : 0 < s.card)
  rw [← mean_sample he hs hne hsub eq]
  exact expect_le hp (hne.mono hsub) fun _ hb => by exact_mod_cast cherries_restrict hb hsub

theorem expect_add (p : Law) (x : Labels) (f g : Hierarchy → ℝ) :
    expect p x (fun h => f h + g h) = expect p x f + expect p x g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : Law) (x : Labels) (f g : Hierarchy → ℝ) :
    expect p x (fun h => f h - g h) = expect p x f - expect p x g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul (p : Law) (x : Labels) (a : ℝ) (f : Hierarchy → ℝ) :
    expect p x (fun h => a * f h) = a * expect p x f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expect_const (hp : ProbabilityLaw p) (hx : x.Nonempty) (a : ℝ) :
    expect p x (fun _ => a) = a := by
  have h : (∑ t ∈ x.powerset.powerset, p x t) = 1 := by simpa [mass] using (hp x hx).2.2
  rw [expect, ← Finset.sum_mul,h,one_mul]

theorem expect_loss (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hy : y.Nonempty) (hn : 3 * y.card ≤ x.card) :
    expect p x (fun h => ∑ c ∈ pairs h, loss x h c) ≤
    6 * (meanCherries p x - meanCherries p y) := by
  obtain ⟨a,b,d,ha,hb,hd,ea,eb,ed,hab,had,hbd⟩ := three_blocks _ hn
  have pos : ∀ s : Labels, s.card = y.card → s.Nonempty :=
    fun s h => Finset.card_pos.mp (by rw [h]; exact Finset.card_pos.mpr hy)
  apply le_trans (expect_le hp ((pos a ea).mono ha) fun _ ht => block_loss ht ha hb hd hab had hbd)
  rw [expect_sub, expect_mul, expect_mul, expect_add, expect_add,
    mean_sample he hs (pos a ea) ha ea, mean_sample he hs (pos b eb) hb eb,
    mean_sample he hs (pos d ed) hd ed]
  unfold meanCherries
  linarith

theorem second_moment (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hg : PairElimination p) (hy : y.Nonempty) (hn : y.card + 2 = x.card) :
    expect p x (fun h => (cherries h : ℝ) ^ 2) =
    expect p x (fun h => ∑ c ∈ pairs h, loss x h c) + meanCherries p x * meanCherries p y := by
  have hx : x.Nonempty := Finset.card_pos.mp (by omega)
  let joined := fun (c : Labels) (h : Hierarchy) =>
    if c ∈ h then (cherries (restrictTree h (x \ c)) : ℝ) else 0
  have term (c : Labels) (hc : c ∈ x.powersetCard 2) :
      expect p x (joined c) = mass p x (fun h => c ∈ h) * meanCherries p y := by
    obtain ⟨hc,h2⟩ := Finset.mem_powersetCard.mp hc
    have hlt : c ⊂ x := Finset.ssubset_iff_subset_ne.mpr
      ⟨hc,fun eq => by subst x; have := Finset.card_pos.mpr hy; omega⟩
    have hrem := Finset.sdiff_nonempty.mpr hlt.2
    rw [← mean_congr he hrem (show (x \ c).card = y.card by
      rw [Finset.card_sdiff_of_subset hc]; omega),meanCherries]
    unfold joined
    have h := joint_average p x (x \ c) (fun h => (cherries h : ℝ)) (fun h => c ∈ h)
    apply Eq.trans _ (h.trans ?_)
    · congr 1
      funext t
      split_ifs <;> rfl
    simp only [(hg x c h2 hlt).2, expect, mul_assoc, Finset.mul_sum]
  have joint : expect p x (fun h => ∑ c ∈ x.powersetCard 2, joined c h) =
      meanCherries p x * meanCherries p y := by
    rw [expect_sum, mean_eq_sum hp hx, Finset.sum_mul]
    exact Finset.sum_congr rfl term
  rw [← joint, ← expect_add]
  apply le_antisymm
  all_goals
    apply expect_le hp hx
    intro h hb
    have e : (x.powersetCard 2).filter (fun c => c ∈ h) = pairs h := by
      ext a
      simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Growth.below hb h.1, h.2⟩, h.1⟩⟩
    simp only [joined, ← Finset.sum_filter, e, loss, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, sub_add_cancel, sq]
    exact le_rfl

theorem variance_bound (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p)
    (hy : y.Nonempty) (hn : 3 * y.card ≤ x.card) :
    expect p x (fun h => (cherries h : ℝ) ^ 2) - meanCherries p x ^ 2 ≤
      6 * (meanCherries p x - meanCherries p y) := by
  have hpos := Finset.card_pos.mpr hy
  let z := Finset.range (x.card - 2)
  have hz : z.card = x.card - 2 := Finset.card_range _
  have hzne : z.Nonempty := Finset.card_pos.mp (by omega)
  have le := mean_mono hp he hs hzne (by omega : z.card ≤ x.card)
  have hx : x.Nonempty := Finset.card_pos.mp (by omega)
  rw [second_moment hp he hg hzne (by omega), sq]
  linarith [mul_le_mul_of_nonneg_left le (mean_nonneg hp hx), expect_loss hp he hs hy hn]

end Bicomb
