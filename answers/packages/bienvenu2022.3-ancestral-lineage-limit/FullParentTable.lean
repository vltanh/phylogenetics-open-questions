import LimitLaw

namespace AncestralLineages
open Finset Filter Topology

abbrev Suffix (n j : ℕ) :=
  (i : {i : Fin (n-1) // j-1 ≤ i.val}) → Fin (i.val.val+1) × Fin (i.val.val+1)

def prefixBook {n j : ℕ} (h : j≤n) (p : Parents n) : Parents j :=
  fun i => p ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le_sub_right h _)⟩

def splitBook {n j : ℕ} (h : j≤n) : Parents n ≃ Parents j × Suffix n j where
  toFun p := (prefixBook h p, fun i => p i.val)
  invFun v i := if hi : i.val < j-1 then v.1 ⟨i.val,hi⟩ else v.2 ⟨i,le_of_not_gt hi⟩
  left_inv p := by
    funext i
    dsimp only
    split_ifs <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext i
      dsimp [prefixBook]
      rw [dif_pos i.isLt]
    · funext i
      dsimp
      rw [dif_neg (not_lt.mpr i.property)]

private def goodPrefixEquiv {n j : ℕ} (h : j≤n) (E : Parents j → Prop) :
    {p : Parents n // E (prefixBook h p)} ≃ {p : Parents j // E p} × Suffix n j where
  toFun p := (⟨prefixBook h p.val,p.property⟩,(splitBook h p.val).2)
  invFun v := ⟨(splitBook h).symm (v.1.val,v.2),by
    change E (((splitBook h) ((splitBook h).symm (v.1.val,v.2))).1)
    rw [Equiv.apply_symm_apply]; exact v.1.property⟩
  left_inv p := Subtype.ext ((splitBook h).symm_apply_apply p.val)
  right_inv v := by
    have hh := (splitBook h).apply_symm_apply (v.1.val,v.2)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hh
    · change ((splitBook h) ((splitBook h).symm (v.1.val,v.2))).2 = v.2
      exact congrArg Prod.snd hh

theorem uniform_prefix {n j : ℕ} (h : j≤n) (E : Parents j → Prop) [DecidablePred E] :
    ((univ.filter (fun p : Parents n => E (prefixBook h p))).card:ℝ)/Fintype.card (Parents n) =
       ((univ.filter E).card:ℝ)/Fintype.card (Parents j) := by
  have ht : Nonempty (Suffix n j) := ⟨fun _ => (0,0)⟩
  have h0 : (Fintype.card (Suffix n j):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have all := Fintype.card_congr (splitBook h)
  have good := Fintype.card_congr (goodPrefixEquiv h E)
  rw [Fintype.card_prod] at all good
  simp only [Fintype.card_subtype] at good
  rw [good,all,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ h0

/-- Uniform choice of a birth-labelled leaf and an entire uniform parent table.
Its focal ancestral graph depends only on rows through the focal birth. -/
noncomputable def fullBookTail (n : ℕ) (M w : ℝ) : ℝ :=
  (∑ j : Fin n,
    ((univ.filter (fun p : Parents n => w <
      (lines (cutoff M n) (prefixBook (show j.val+1≤n from j.isLt) p):ℝ)/Real.sqrt n)).card:ℝ) /
      Fintype.card (Parents n))/(n:ℝ)

theorem fullBookTail_eq (n : ℕ) (M w : ℝ) : fullBookTail n M w = uniformLeafTail n M w := by
  unfold fullBookTail uniformLeafTail
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact uniform_prefix (show j.val+1≤n from j.isLt)
    (fun p : Parents (j.val+1) => w < (lines (cutoff M n) p:ℝ)/Real.sqrt n)

theorem bls_lineage_limit (source : JansonCutTail) {M : ℝ} (hM : 0<M) (w : ℝ) :
    Tendsto (fun n => fullBookTail n M w) atTop (𝓝 ((limitLaw M).real (Set.Ioi w))) := by
  simpa only [fullBookTail_eq] using lineage_survival_converges source hM w

end AncestralLineages
