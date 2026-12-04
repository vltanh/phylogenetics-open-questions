import TkfWordOverlap.Limit

open scoped BigOperators Classical Topology
open Filter

namespace TkfWordOverlap

variable {A I : Type} {v v₀ v₁ : ℕ}

theorem retained_counts_reconstruct [DecidableEq A] (a : A) (h : ℕ)
    (b c : WordBundle A I)
    (hp : ∀ i, (b i).take h = (c i).take h)
    (hs : ∀ i, (b i).drop ((b i).length - h) = (c i).drop ((c i).length - h))
    (heq : ∀ j, retainedCount a h b j = retainedCount a h c j) :
    observe (h + 1) b = observe (h + 1) c := by
  sorry

theorem variable_length_unit_blocks [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] (ha : 2 ≤ Fintype.card A) (a : A) (h : ℕ) :
    ∃ (b : WordBundle A I) (changes : Coordinate A I a h → WordBundle A I),
      hasEnds a h b ∧ (∀ i, 2 * h ≤ (b i).length) ∧
      ∀ j, hasEnds a h (changes j) ∧
        ∀ (pre post : WordBundle A I) (l : Coordinate A I a h),
          retainedCount a h (concatenate pre [changes j] post) l =
            retainedCount a h (concatenate pre [b] post) l + (if j = l then 1 else 0) := by
  sorry

theorem concatenated_block_overlap [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (a : A) (h : ℕ)
    (b : WordBundle A I) (changes : Coordinate A I a h → WordBundle A I)
    (hb : hasEnds a h b) (hd : Function.Injective changes)
    (hne : ∀ j, changes j ≠ b) (hc : ∀ j, hasEnds a h (changes j))
    (hshift : ∀ (pre post : WordBundle A I) (j l : Coordinate A I a h),
      retainedCount a h (concatenate pre [changes j] post) l =
        retainedCount a h (concatenate pre [b] post) l + (if j = l then 1 else 0))
    (pre post : WordBundle A I) (hl : ∀ i, (pre i).length = h ∧ (post i).length = h)
    (V D q : ℝ) (hq : 0 < q) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ p₀ p₁ : BundleMass A I, bundleLaw p₀ → bundleLaw p₁ →
        (∀ p ∈ ({p₀, p₁} : Set (BundleMass A I)), q ≤ p b ∧ ∀ j, q ≤ p (changes j)) →
        (∀ p ∈ ({p₀, p₁} : Set (BundleMass A I)), ∀ i,
          Summable (fun x => p x * ((x i).length : ℝ) ^ 2) ∧
            (∑' x, p x * ((x i).length : ℝ) ^ 2) ≤ V) →
        (∀ j, |anchoredMean a h N pre post p₀ j - anchoredMean a h N pre post p₁ j| ≤ D * Real.sqrt N) →
        eta ≤ overlap (anchoredMass h N pre post p₀) (anchoredMass h N pre post p₁) := by
  sorry

theorem independent_ancestral_families [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (K₀ : Kernel r false) (K₁ : Kernel r true)
    (T : Tree I v) (m k : ℕ) (z : Observation A I k) :
    countMass r K₁ T m k z = familiesMass r K₀ K₁ T m k z := by
  sorry

theorem mortal_family_mean [Fintype A] [DecidableEq A] [Fintype I]
    (r : Rates A) (K : Kernel r false) (T : Tree I v) (i : I) :
    (∑' b : WordBundle A I,
      treeBundleMass r false K T (oneLetter r) b * ((b i).length : ℝ)) =
        Real.exp ((r.insertion - r.deletion) * T.depth (T.tip i)) := by
  sorry

theorem tkf_equal_tip_times_overlap [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (T₀ : Tree I v₀) (T₁ : Tree I v₁)
    (ht : ∀ i, T₀.depth (T₀.tip i) = T₁.depth (T₁.tip i))
    (r : Rates A) (hsub : r.insertion < r.deletion)
    (K₀ : Kernel r false) (K₁ : Kernel r true) (k : ℕ) (hk : 0 < k) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      eta ≤ overlap (countMass r K₁ T₀ m k) (countMass r K₁ T₁ m k) := by
  sorry

theorem tkf_stationary_near_critical_overlap [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (T₀ : Tree I v₀) (T₁ : Tree I v₁)
    (rBase : Rates A) (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (k : ℕ) (hk : 0 < k) :
    ∃ eta tolerance : ℝ, 0 < eta ∧ 0 < tolerance ∧
      ∀ r : Rates A, r.frequency = rBase.frequency → r.substitution = rBase.substitution →
        lo ≤ r.insertion → r.deletion ≤ hi →
        0 < r.deletion - r.insertion → r.deletion - r.insertion ≤ tolerance →
        ∀ (_K₀ : Kernel r false) (K₁ : Kernel r true),
          eta ≤ stationaryOverlap r K₁ T₀ T₁ k := by
  sorry

theorem tkf_equal_tip_times_contiguous [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (T₀ : Tree I v₀) (T₁ : Tree I v₁)
    (ht : ∀ i, T₀.depth (T₀.tip i) = T₁.depth (T₁.tip i))
    (r : Rates A) (hsub : r.insertion < r.deletion)
    (_K₀ : Kernel r false) (K₁ : Kernel r true) (k : ℕ) (hk : 0 < k)
    (E : ℕ → Observation A I k → Prop) :
    (Tendsto (fun m => countEventMass r K₁ T₀ m k (E m)) atTop (𝓝 0) ↔
      Tendsto (fun m => countEventMass r K₁ T₁ m k (E m)) atTop (𝓝 0)) := by
  sorry

theorem tkf_stationary_near_critical_contiguous [Fintype A] [DecidableEq A]
    [Fintype I] [Nonempty I] (ha : 2 ≤ Fintype.card A)
    (T₀ : Tree I v₀) (T₁ : Tree I v₁) (rate : ℕ → Rates A) (lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hstationary : ∀ j, (rate j).frequency = (rate 0).frequency ∧
        (rate j).substitution = (rate 0).substitution)
    (hcompact : ∀ j, lo ≤ (rate j).insertion ∧ (rate j).deletion ≤ hi)
    (hsub : ∀ j, (rate j).insertion < (rate j).deletion)
    (hcritical : Tendsto (fun j => (rate j).deletion - (rate j).insertion) atTop (𝓝 0))
    (_K₀ : ∀ j, Kernel (rate j) false) (K₁ : ∀ j, Kernel (rate j) true)
    (k : ℕ) (hk : 0 < k) (E : ℕ → ℕ → Observation A I k → Prop) :
    (Tendsto (fun j => stationaryEventMass (rate j) (K₁ j) T₀ k (E j)) atTop (𝓝 0) ↔
      Tendsto (fun j => stationaryEventMass (rate j) (K₁ j) T₁ k (E j)) atTop (𝓝 0)) := by
  sorry


theorem divergence_and_retained_reconstruct [Fintype A] [DecidableEq A]
    (a : A) (h : ℕ) (b c : WordBundle A I)
    (hd : ∀ i v, observedDivergence (observe (h + 1) b) i v =
      observedDivergence (observe (h + 1) c) i v)
    (heq : ∀ j, retainedCount a h b j = retainedCount a h c j) :
    observe (h + 1) b = observe (h + 1) c := by
  sorry

theorem multinomial_lattice_translation (d : ℕ) (j : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 0 < J →
      (∑' z : Fin d → ℤ, |projectedMultinomialMass d J z -
        projectedMultinomialMass d J (fun i => z i - if i = j then 1 else 0)|) ≤
        C / Real.sqrt J := by
  sorry

theorem tkf_equal_tip_times_overlap_limit [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (ha : 2 ≤ Fintype.card A) (T₀ : Tree I v₀) (T₁ : Tree I v₁)
    (ht : ∀ i, T₀.depth (T₀.tip i) = T₁.depth (T₁.tip i))
    (r : Rates A) (hsub : r.insertion < r.deletion)
    (K₀ : Kernel r false) (K₁ : Kernel r true) (k : ℕ) (hk : 0 < k) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      Tendsto (fun m => overlap (countMass r K₁ T₀ m k) (countMass r K₁ T₁ m k))
        atTop (𝓝 η) := by
  sorry

end TkfWordOverlap
