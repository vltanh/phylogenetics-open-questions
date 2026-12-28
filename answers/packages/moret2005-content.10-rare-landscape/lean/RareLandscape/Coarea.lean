module

public import RareLandscape.Tree

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

lemma leaf_extend (T : Tree X V) (y : Pattern X S) (g : S) :
    ∃ η : V → S, LeafMatch T y η :=
  ⟨Function.extend T.leaf y (fun _ => g), T.leaf.injective.extend_apply y _⟩

lemma cut_witness (T : Tree X V) (side : X → Bool) :
    ∃ η : V → Bool, LeafMatch T side η ∧ CutCost T side = numFlips T η := by
  obtain ⟨η,hη⟩ := leaf_extend T side false
  exact Nat.sInf_mem (s := {k | ∃ σ : V → Bool, LeafMatch T side σ ∧ k = numFlips T σ})
    ⟨_,η,hη,rfl⟩

lemma cut_le (T : Tree X V) (side : X → Bool) (η : V → Bool) (hη : LeafMatch T side η) :
    CutCost T side ≤ numFlips T η := Nat.sInf_le ⟨η,hη,rfl⟩

variable [Fintype V]

omit [DecidableEq V] in
def active (f : V → ℝ) := univ.filter fun v => 0 < f v

/-- Discrete coarea. Removing a forced monochromatic edge leaves the same bound. -/
lemma coarea (T : Tree X V) (side : X → Bool) (s : Finset (V × V))
    (k : ℕ) (hk : ∀ η : V → Bool, LeafMatch T side η →
      k ≤ ∑ e ∈ s, if η e.1 = η e.2 then 0 else (1 : ℕ))
    (d : ℝ) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hx : ∀ x, f (T.leaf x) = if side x then d else 0) :
    d*k ≤ ∑ e ∈ s, |f e.1 - f e.2| := by
  by_cases hd : d ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hd (by positivity)).trans
      (sum_nonneg fun _ _ => abs_nonneg _)
  have hd' := lt_of_not_ge hd
  let b (v : V) := decide (0 < f v)
  have hb : LeafMatch T side b := by
    intro x
    simp only [b,hx]; cases side x <;> simp [hd']
  by_cases h : (active f).Nonempty
  · obtain ⟨v,hv,hmin⟩ := exists_min_image _ f h
    have hp := (mem_filter.mp hv).2
    have hv' (i : V) (hi : 0 < f i) := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    let g (i : V) := if 0 < f i then f i - f v else 0
    have hg (i : V) : 0 ≤ g i := by
      unfold g
      split
      · exact sub_nonneg.mpr (hv' _ ‹_›)
      exact le_rfl
    have hgy (x : X) : g (T.leaf x) = if side x then d - f v else 0 := by
      simp only [g,hx]; cases side x <;> simp [hd']
    have hs : active g ⊂ active f := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨v,hv,by simp [active,g]⟩
      intro i hi
      have hi' := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by
        by_contra hn; simp [g,hn] at hi'⟩
    have h₀ := coarea T side s k hk _ g hg hgy
    have h₁ : (k : ℝ) ≤ ∑ e ∈ s, if b e.1 = b e.2 then 0 else (1:ℝ) := by
      exact_mod_cast hk b hb
    calc
      _ = (d-f v)*k + f v*k := by ring
      _ ≤ _ := by
        refine (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hp.le)).trans ?_
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun e _ => ?_
        have h₁ := hf e.1
        have h₂ := hf e.2
        rcases lt_or_eq_of_le h₁ with h₁|h₁ <;> rcases lt_or_eq_of_le h₂ with h₂|h₂
        · simp [b,g,h₁,h₂]
        · simp [b,g,h₁,← h₂,abs_of_nonneg (sub_nonneg.mpr (hv' e.1 h₁)),abs_of_pos h₁]
        · simp [b,g,h₂,← h₁,abs_of_nonpos (sub_nonpos.mpr (hv' e.2 h₂)),abs_of_pos h₂]
        · simp [b,g,← h₁,← h₂]
  · have hz (i : V) : b i = false := by
      have hi : ¬0 < f i := fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      simp [b,hi]
    have h₀ := hk b hb
    simp [hz] at h₀
    rw [h₀, Nat.cast_zero, mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
termination_by (active f).card
decreasing_by exact card_lt_card hs

lemma metric_lower (T : Tree X V) (d : S → S → ℝ) (hd : IsDistance d)
    (side : X → Bool) (s : Finset (V × V)) (hk : ∀ η : V → Bool, LeafMatch T side η →
      CutCost T side ≤ ∑ e ∈ s, if η e.1 = η e.2 then 0 else (1 : ℕ))
    (g h : S) (η : V → S) (hη : LeafMatch T (fun x => if side x then h else g) η) :
    d g h * (CutCost T side : ℝ) ≤ ∑ e ∈ s, d (η e.1) (η e.2) := by
  obtain ⟨hn,hz,hs,ht⟩ := hd
  have hx (x : X) : d g (η (T.leaf x)) = if side x then d g h else 0 := by
    simp only [hη x]; cases side x <;> simp [(hz g g).mpr rfl]
  apply le_trans (coarea T side s _ hk _ (fun v => d g (η v)) (fun v => hn _ _) hx)
  refine sum_le_sum fun e _ => abs_le.mpr ⟨?_,?_⟩
  · linarith [ht g (η e.1) (η e.2)]
  · linarith [ht g (η e.2) (η e.1),hs (η e.1) (η e.2)]

/-- Lemma 1, min-cut cost for a two-state pattern in an arbitrary metric. -/
theorem two_state_cost (T : Tree X V) (d : S → S → ℝ) (hd : IsDistance d)
    (side : X → Bool) (g h : S) :
    Parsimony T d (fun x => if side x then h else g) =
      d g h * (CutCost T side : ℝ) := by
  obtain ⟨η,hη,hw⟩ := cut_witness T side
  let σ (v : V) := if η v then h else g
  have hx : LeafMatch T (fun x => if side x then h else g) σ := fun x => by simp [σ,hη x]
  have hc : d g h * (CutCost T side : ℝ) = ∑ e ∈ T.arcs, d (σ e.1) (σ e.2) := by
    rw [hw, numFlips, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    cases he : η e.1 <;> cases hf : η e.2 <;>
      simp [σ,he,hf,(hd.2.1 g g).mpr rfl,(hd.2.1 h h).mpr rfl,hd.2.2.1 h g]
  let W := {r | ∃ τ : V → S, LeafMatch T (fun x => if side x then h else g) τ ∧
      r = ∑ e ∈ T.arcs, d (τ e.1) (τ e.2)}
  have hm : d g h * (CutCost T side : ℝ) ∈ W := ⟨σ,hx,hc⟩
  have hl : ∀ r ∈ W, d g h * (CutCost T side : ℝ) ≤ r := by
    rintro _ ⟨τ,hτ,rfl⟩
    exact metric_lower T d hd side T.arcs (cut_le T side) g h τ hτ
  exact le_antisymm (csInf_le ⟨_,hl⟩ hm) (le_csInf ⟨_,hm⟩ hl)

end RareLandscapeProof
