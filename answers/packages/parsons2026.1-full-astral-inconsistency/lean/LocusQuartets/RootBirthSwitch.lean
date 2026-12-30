module

public import LocusQuartets.RootBirthSwap

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open Kingman

/-- A mother transposition taking the target split xy to the specified rival. -/
inductive Switch : ℕ → ℕ → Split → Prop
  | yz : Switch 1 2 .xz
  | xw : Switch 0 3 .xz
  | yw : Switch 1 3 .xw
  | xz : Switch 0 2 .xw

variable {i j m S : ℕ} {s : Split}

theorem Switch.four (h : Switch i j s) : Equiv.swap i j 4 = 4 := by
  cases h <;> decide

theorem Switch.fixed_slots (h : Switch i j s) (hm : lineages 31 ⊆ lineages m) :
    permute (Equiv.swap i j) m = m := by
  apply fixed
  apply iff_of_true <;> apply hm <;> cases h <;> decide +kernel

private theorem transposed (i j a k : ℕ) :
    present (permute (Equiv.swap i j) a) (2^k) =
      present a (2^(Equiv.swap i j k)) := by
  simpa only [permute_bit, Equiv.swap_apply_self] using
    permute_present (Equiv.swap i j) a (2^(Equiv.swap i j k))

private theorem Switch.colors_eq (h : Switch i j s) (a : ℕ) :
    colors (maternal S) (permute (Equiv.swap i j) a) = colors (maternal S) a := by
  let b := permute (Equiv.swap i j) a
  change present b (2^0) + present b (2^1) + present b (2^2) + present b (2^3) =
    present a (2^0) + present a (2^1) + present a (2^2) + present a (2^3)
  simp only [b,transposed]
  cases h <;> simp [Equiv.swap_apply_def] <;> omega

private theorem choices_one (S a : ℕ) : choices (maternal S) a = 1 := by
  have h (k : ℕ) : max 1 (size (a &&& 2^k)) = 1 := by
    apply max_eq_left
    rw [← lineages_card,lineages_inter]
    apply le_trans (Finset.card_le_card Finset.inter_subset_right)
    simp [lineages]
  have h' (k i : ℕ) (he : k = 2^i) : max 1 (size (a &&& k)) = 1 := he.symm ▸ h i
  simp only [maternal,choices,h' 1 0 rfl,h' 2 1 rfl,h' 4 2 rfl,h' 8 3 rfl,Nat.mul_one]

private def code (x y z : ℕ) : Split :=
  if x == y then .xy else if x == z then .xz else .xw

private theorem code_swap (x y z w : Fin 2) (h : x.val + y.val + z.val + w.val = 2) :
    code x z y = Equiv.swap Split.xy .xz (code x y z) ∧
    code w y z = Equiv.swap Split.xy .xz (code x y z) ∧
    code x w z = Equiv.swap Split.xy .xw (code x y z) ∧
    code z y x = Equiv.swap Split.xy .xw (code x y z) := by
  revert h w z y x
  decide +kernel

private theorem Switch.pairing_eq (h : Switch i j s) (a : ℕ) (ha : colors (maternal S) a = 2) :
    pairing (maternal S) (permute (Equiv.swap i j) a) =
      Equiv.swap Split.xy s (pairing (maternal S) a) := by
  let b := permute (Equiv.swap i j) a
  change (if present b (2^0) == present b (2^1) then Split.xy
    else if present b (2^0) == present b (2^2) then Split.xz else Split.xw) = _
  simp only [b,transposed]
  have bound (k : ℕ) : present a k < 2 := by unfold present; split <;> decide
  obtain ⟨h₀,h₁,h₂,h₃⟩ := code_swap ⟨_,bound 1⟩ ⟨_,bound 2⟩ ⟨_,bound 4⟩ ⟨_,bound 8⟩ ha
  cases h
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private theorem swap_match (s a b : Split) :
    (Equiv.swap Split.xy s a == Equiv.swap Split.xy s b) = (a == b) := by
  cases s <;> cases a <;> cases b <;> decide

private theorem Switch.accepts_eq (h : Switch i j s) (q : Split) (a b e : ℕ) :
    accepts (maternal S) (Equiv.swap Split.xy s q) (permute (Equiv.swap i j) a)
      (permute (Equiv.swap i j) b) e = accepts (maternal S) q a b e := by
  have no {k : ℕ} (hk : k ≠ 2) : (k == 2) = false :=
    Bool.eq_false_iff.mpr fun h' => hk (beq_iff_eq.mp h')
  simp only [accepts,h.colors_eq]
  by_cases ha : colors (maternal S) a = 2
  · rw [h.pairing_eq a ha, swap_match]
    by_cases hb : colors (maternal S) b = 2
    · rw [h.pairing_eq b hb, swap_match]
    · simp [no hb]
  · by_cases hb : colors (maternal S) b = 2
    · rw [h.pairing_eq b hb, swap_match]
      simp [no ha]
    · simp [no ha,no hb]

/-- Swapping the two mothers exchanges their associated quartet scores
on every genealogy admitting the swap. -/
theorem Switch.score_eq {t : Tree} (h : Switch i j s) (ht : t.On m)
    (hu : Safe i j t) (S : ℕ) (agg : Bool) (q : Split) (e w : ℕ) :
    score (maternal S) agg (Equiv.swap Split.xy s q) (relabel (Equiv.swap i j) t) e w =
      score (maternal S) agg q t e w := by
  induction ht generalizing e w with
  | leaf => rfl
  | @join k a b l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq,← hr.mask_eq] at hd
    obtain ⟨h₁,h₂,hs⟩ := hu.fork (S := S) hd (by rwa [hl.mask_eq]) (by rwa [hr.mask_eq]) h.four
    rw [relabel,orderedJoin]
    split
    · simp only [score,relabel_mask,hs,h.colors_eq,h.accepts_eq,choices_one,ihl h₁,ihr h₂]
    · rw [score_swap]
      simp only [score,relabel_mask,hs,h.colors_eq,h.accepts_eq,choices_one,ihl h₁,ihr h₂]

def maternalGap (S : ℕ) (agg : Bool) (s : Split) (t : Tree) : ℝ :=
  (score (maternal S) agg .xy t 0 1 : ℝ) - score (maternal S) agg s t 0 1

theorem Switch.negates {t : Tree} (h : Switch i j s) (ht : t.On m)
    (hu : Free i j t) (S : ℕ) (agg : Bool) :
    maternalGap S agg s (relabel (Equiv.swap i j) t) = -maternalGap S agg s t := by
  have ha := h.score_eq ht (.inr (.inr hu)) S agg .xy 0 1
  have hb := h.score_eq ht (.inr (.inr hu)) S agg s 0 1
  rw [Equiv.swap_apply_left] at ha
  rw [Equiv.swap_apply_right] at hb
  rw [maternalGap,maternalGap,ha,hb,neg_sub]

end LocusQuartets.Root.Birth
