import IndelACS.Main

namespace IndelACSChallenge

open IndelACS

noncomputable section

variable {α : Type*} [DecidableEq α] {x y : List α}

theorem cut_script (s : List (Column α)) (n : ℕ) (hn : n ≤ (source s).length) :
    ∃ p q, s = p ++ q ∧ (source p).length = n := by
  exact IndelACS.cut_script s n hn

theorem realizable_restrict {x y : List α} {k first last i j : ℕ}
    (h : Realizable x y k first last)
    (hli : first ≤ i) (hij : i ≤ j) (hjr : j ≤ last) : Realizable x y k i j := by
  exact IndelACS.realizable_restrict h hli hij hjr

theorem realizable_length_bound {x y : List α} {k first last : ℕ}
    (h : Realizable x y k first last) : last - first ≤ y.length + k := by
  exact IndelACS.realizable_length_bound h

theorem candidate_anchored (a : Anchor x y) {k e : ℕ} (he : e ≤ k) :
    AnchoredInterval a k (candidateLeft a e) (candidateRight a k e) := by
  exact IndelACS.candidate_anchored a he

theorem anchored_realizable {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) : Realizable x y k first last := by
  exact IndelACS.anchored_realizable h

theorem anchored_dominated {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) :
    ∃ e ≤ k, candidateLeft a e ≤ first ∧ last ≤ candidateRight a k e := by
  exact IndelACS.anchored_dominated h

theorem coverage_compression (a : Anchor x y) (k i j : ℕ) :
    Covered a k i j ↔ i ≤ j ∧
      ∃ e ≤ k, candidateLeft a e ≤ i ∧ j ≤ candidateRight a k e := by
  exact IndelACS.coverage_compression a k i j

theorem covered_realizable {a : Anchor x y} {k i j : ℕ}
    (h : Covered a k i j) : Realizable x y k i j := by
  exact IndelACS.covered_realizable h

theorem exactProfile_eq_compressed (a : Anchor x y) (k i : ℕ) :
    exactProfile a k i = compressedProfile a k i := by
  exact IndelACS.exactProfile_eq_compressed a k i

theorem family_exactProfile_eq_compressed (anchors : Finset (Anchor x y)) (k i : ℕ) :
    familyExactProfile anchors k i = familyCompressedProfile anchors k i := by
  exact IndelACS.family_exactProfile_eq_compressed anchors k i

theorem candidate_count {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k : ℕ) : (compressedIntervals a k).card ≤ k + 1 := by
  exact IndelACS.candidate_count a k

theorem prefixEndpoint_zero (intervals : Finset (ℕ × ℕ)) :
    prefixEndpoint intervals 0 = endpointBucket intervals 0 := by
  exact IndelACS.prefixEndpoint_zero intervals

theorem prefixEndpoint_succ (intervals : Finset (ℕ × ℕ)) (i : ℕ) :
    prefixEndpoint intervals (i + 1) =
      max (prefixEndpoint intervals i) (endpointBucket intervals (i + 1)) := by
  exact IndelACS.prefixEndpoint_succ intervals i

theorem interval_sweep (intervals : Finset (ℕ × ℕ)) (i : ℕ) :
    intervals.sup (fun p => intervalValue p.1 p.2 i) = prefixEndpoint intervals i - i := by
  exact IndelACS.interval_sweep intervals i

theorem compressed_sweep {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k i : ℕ) :
    compressedProfile a k i = prefixEndpoint (compressedIntervals a k) i - i := by
  exact IndelACS.compressed_sweep a k i

theorem frontier_state_count (k : ℕ) :
    (∑ e ∈ Finset.range (k + 1), (2 * e + 1)) = (k + 1) ^ 2 := by
  exact IndelACS.frontier_state_count k

theorem mismatch_anchor_dominated {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) {k e f first last : ℕ} {sx sy tx ty : List α}
    (hbudget : e + f ≤ k) (hsx : SuffixOf sx a.beforeX) (hsy : SuffixOf sy a.beforeY)
    (htx : PrefixOf tx a.afterX) (hty : PrefixOf ty a.afterY)
    (hleft : MismatchWithin e sx sy) (hright : MismatchWithin f tx ty)
    (hfirst : first + sx.length = a.beforeX.length)
    (hlast : last = a.beforeX.length + a.word.length + tx.length) :
    ∃ b ≤ k, candidateLeft a b ≤ first ∧ last ≤ candidateRight a k b := by
  exact IndelACS.mismatch_anchor_dominated a hbudget hsx hsy htx hty hleft hright hfirst hlast

theorem sharp_interval (k i : ℕ) (hi : i ≤ k) :
    AnchoredInterval (sharpAnchor k) k i (i + k + 1) := by
  exact IndelACS.sharp_interval k i hi

theorem sharp_profile (k i : ℕ) (hi : i ≤ k) :
    compressedProfile (sharpAnchor k) k i = k + 1 := by
  exact IndelACS.sharp_profile k i hi

theorem sharp_minimum_interval_count (k : ℕ) (intervals : Finset (ℕ × ℕ))
    (hvalid : ∀ p ∈ intervals, Realizable (sharpSource k) [true] k p.1 p.2)
    (hcover : ∀ i ≤ k, ∃ p ∈ intervals, p.1 ≤ i ∧ i + (k + 1) ≤ p.2) :
    k + 1 ≤ intervals.card := by
  exact IndelACS.sharp_minimum_interval_count k intervals hvalid hcover

end

end IndelACSChallenge
