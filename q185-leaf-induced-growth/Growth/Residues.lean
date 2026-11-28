module
public import Growth.BaseCases
public import Growth.Limit
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! # Positive leading constants along residue classes modulo ten -/
@[expose] public section
namespace LeafGrowth
open Finset Filter Topology
set_option maxRecDepth 10000

private theorem read_outside (u : List ℕ) {z : ℕ} (hz : z ∉ deck G) :
    readWord u z ∉ deck G := by
  induction u with
  | nil => exact hz
  | cons a u ih => exact fun h => ih (children_mem h).2

private theorem prefix_outside (u v : List ℕ) {x y : ℕ} (_hx : x ∉ deck G) (hy : y ∉ deck G)
    (hu : ∀ a ∈ u, a ∈ deck G) (hv : ∀ a ∈ v, a ∈ deck G)
    (he : readWord u x = readWord v y) : u <+: v ∨ v <+: u := by
  induction u generalizing v with
  | nil => exact Or.inl (by simp)
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (by simp)
    | cons b v =>
      rcases fork_inj he with ⟨rfl,h⟩|⟨h,_⟩
      · rcases ih v (fun s hs => hu s (List.mem_cons_of_mem _ hs))
            (fun s hs => hv s (List.mem_cons_of_mem _ hs)) h with hc|hc
        · exact Or.inl (by simpa using hc)
        · exact Or.inr (by simpa using hc)
      · exact (read_outside v hy (h ▸ hu _ (List.mem_cons_self ..))).elim

/-- Attaching one period preserves at least 65 copies of the portion of the
deck outside the nine side shapes, as well as all nine side shapes. -/
theorem block_pump (t : Tree) :
    65 * ((deck t).card - 9) + 9 ≤ (deck (attach block t)).card := by
  let outside := deck t \ deck G
  let pairs := codewords ×ˢ outside
  let emit (q : List ℕ × ℕ) := readWord q.1 q.2
  have hc : ∀ u ∈ codewords, ∀ s ∈ u, s ∈ deck G := by decide +kernel
  have hinj : Set.InjOn emit (↑pairs) := by
    rintro ⟨u,x⟩ hux ⟨v,y⟩ hvy he
    obtain ⟨hu,hx⟩ := mem_product.mp hux
    obtain ⟨hv,hy⟩ := mem_product.mp hvy
    have h := prefix_outside u v (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 (hc u hu) (hc v hv) he
    have e := h.elim (codeFacts.2.2 _ hu _ hv) (fun h' => (codeFacts.2.2 _ hv _ hu h').symm)
    subst v
    exact Prod.ext rfl (read_injective u he)
  have hdis : Disjoint (pairs.image emit) (deck G) := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨⟨u,x⟩,hq,rfl⟩ := mem_image.mp hz
    exact read_outside u (mem_sdiff.mp (mem_product.mp hq).2).2
  have hsub : pairs.image emit ∪ deck G ⊆ deck (attach block t) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨⟨u,x⟩,hq,rfl⟩ := mem_image.mp h
      obtain ⟨hu,hx⟩ := mem_product.mp hq
      exact read_mem (mem_sdiff.mp hu).1 (mem_sdiff.mp hx).1
    · exact mem_merge.mpr (.inr (.inl (mem_merge.mpr (.inr (.inl
        (mem_merge.mpr (.inr (.inl (mem_merge.mpr (.inl h))))))))))
  have hn : (deck G).card = 9 := by decide
  have hb := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_image_of_injOn hinj,card_product,codeFacts.1,hn] at hb
  have hs := card_le_card_sdiff_add_card (s := deck t) (t := deck G)
  rw [hn] at hs
  dsimp [outside] at hb
  omega

private theorem deck_upper_real (t : Tree) (hn : 10 ≤ leaves t) :
    ((deck t).card : ℝ) ≤ p^(leaves t) := by
  have h := count_of_valid (all_valid base_valid t hn firstRow first_mem)
  have hp := pow_nonneg p_pos.le (leaves t)
  linarith

private def countsAt (n : ℕ) : Set ℝ := {s : ℝ | ∃ t, leaves t = n ∧ s = ((deck t).card : ℝ)}

private theorem count_mem {n t} (h : leaves t = n) : ((deck t).card : ℝ) ∈ countsAt n :=
  ⟨t,h,rfl⟩

private theorem bounded {n} (hn : 10 ≤ n) : BddAbove (countsAt n) := by
  refine ⟨p^n,?_⟩
  rintro _ ⟨t,rfl,rfl⟩
  exact deck_upper_real t hn

private theorem count_le_ext {t n} (ht : leaves t = n) (hn : 10 ≤ n) :
    ((deck t).card : ℝ) ≤ extremal n :=
  le_csSup (bounded hn) (count_mem ht)

private theorem attained (n : ℕ) (hn : 10 ≤ n) :
    ∃ t, leaves t = n ∧ extremal n = ((deck t).card : ℝ) := by
  let A := {m : ℕ | ∃ t, leaves t = n ∧ m = (deck t).card}
  obtain ⟨t,ht,_⟩ := lower_witness n (by omega)
  have hne : A.Nonempty := ⟨_,t,ht,rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨⌈p^n⌉₊,?_⟩
    rintro m ⟨u,hu,rfl⟩
    have hreal : ((deck u).card : ℝ) ≤ (⌈p^n⌉₊ : ℕ) := by
      apply (deck_upper_real u (by omega)).trans
      simpa [hu] using Nat.le_ceil (p^n)
    exact_mod_cast hreal
  have hm := Nat.sSup_mem hne hbdd
  obtain ⟨u,hu,he⟩ := hm
  refine ⟨u,hu,le_antisymm ?_ ?_⟩
  · apply csSup_le (s := countsAt n) ⟨_,count_mem ht⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [← he]
    exact_mod_cast le_csSup hbdd (show (deck v).card ∈ A from ⟨v,hv,rfl⟩)
  · exact count_le_ext hu hn

private theorem upper_ext (n : ℕ) (hn : 10 ≤ n) : extremal n ≤ p^n := by
  obtain ⟨t,rfl,h⟩ := attained n hn
  rw [h]; exact deck_upper_real t hn

/-- Adding ten leaves multiplies the shifted extremal count by at least 65. -/
theorem extremal_pump (n : ℕ) (hn : 10 ≤ n) :
    65 * (extremal n - 9) ≤ extremal (n+10) - 9 := by
  obtain ⟨t,ht,he⟩ := attained n hn
  have sz : leaves (attach block t) = n+10 := by
    change 1+(2+(1+(6+leaves t))) = n+10; omega
  have mem : ((deck (attach block t)).card : ℝ) ≤ extremal (n+10) := count_le_ext sz (by omega)
  have hp := block_pump t
  have hlo : 65*(deck t).card ≤ (deck (attach block t)).card+576 := by omega
  have hreal : 65*((deck t).card : ℝ) ≤ (deck (attach block t)).card+576 := by exact_mod_cast hlo
  rw [he]; linarith

/-- The starting offset n can be any number at least ten and hence represents
every residue class. The unshifted extremal count has a positive leading constant. -/
theorem residue_limit (n : ℕ) (hn : 10 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℕ => extremal (10*t+n)/65^t) atTop (𝓝 c) := by
  let f (t : ℕ) := (extremal (10*t+n)-9)/65^t
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro t
    have h := extremal_pump (10*t+n) (by omega)
    dsimp [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    calc
      _ = (65*(extremal (10*t+n)-9))*65^t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa [Nat.mul_succ,Nat.add_right_comm] using h)
        (by positivity)
  have hb : BddAbove (Set.range f) := by
    refine ⟨p^n,?_⟩
    rintro _ ⟨t,rfl⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ)<65^t)).mpr
    have h := upper_ext (10*t+n) (by omega)
    rw [pow_add,pow_mul,p_ten] at h
    linarith [mul_comm (p^n) ((65:ℝ)^t)]
  refine ⟨⨆ t, f t,?_,?_⟩
  · apply lt_of_lt_of_le _ (le_ciSup hb 1)
    obtain ⟨t,ht,hcard⟩ := lower_witness (10+n) (by omega)
    have hm' : ((deck t).card : ℝ) ≤ extremal (10+n) := count_le_ext ht (by omega)
    have hpow : 65^1 ≤ 65^((10+n-7)/10) := Nat.pow_le_pow_right (by decide) (by omega)
    have h65 : (65:ℝ) ≤ (deck t).card := by exact_mod_cast hpow.trans hcard
    dsimp [f]; norm_num; linarith
  · have hz : Tendsto (fun t : ℕ => (9:ℝ)/65^t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 65⁻¹) (by norm_num)).const_mul 9
    have h := (tendsto_atTop_ciSup hm hb).add hz
    simpa [f,sub_div] using h

end LeafGrowth
