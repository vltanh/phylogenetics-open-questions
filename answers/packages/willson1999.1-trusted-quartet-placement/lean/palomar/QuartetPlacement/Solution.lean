module
public import QuartetPlacement.Decoding
public section
namespace QuartetPlacementChallenge
open QuartetPlacement

/-- Theorem 1. -/
theorem balanced_query (T : Tree) (w : Addr → Bool) (m : ℕ) (hm : m = count T w)
    (large : 2 ≤ m) : ∃ q, site T q ∧ balanced ((m+1)/2) (buckets T w 0 q) := by
  exact QuartetPlacement.balanced_query T w m hm large

/-- Theorem 1. -/
theorem adjacent_detect (q p : Addr) (b : Bool) :
    reply q p ≠ reply q (p++[b]) ↔ q=p := by
  exact QuartetPlacement.adjacent_detect q p b

/-- Theorem 2. -/
theorem certificate_iff (T : Tree) (Q : Addr → Prop) (e : Addr) (h : valid T e) :
    certifies T Q e ↔ ∀ q, endpoint T e q → Q q := by
  exact QuartetPlacement.certificate_iff T Q e h

/-- Theorem 3. -/
theorem universal_iff (T : Tree) (Q : Addr → Prop) :
    (∀ e, valid T e → certifies T Q e) ↔ ∀ q ∈ sites T, Q q := by
  exact QuartetPlacement.universal_iff T Q

/-- Theorem 3. -/
theorem site_count (T : Tree) : (sites T).card + 1 = leaves T := by
  exact QuartetPlacement.site_count T

/-- Theorem 4. -/
theorem robust_certificate (T : Tree) (w : Addr → ℕ) (e : Addr) (r : ℕ)
    (he : valid T e) :
    (∀ f, valid T f → e ≠ f → r ≤ separation T w e f) ↔
    ∀ q, endpoint T e q → r ≤ w q := by
  exact QuartetPlacement.robust_certificate T w e r he

/-- Theorem 4. -/
theorem robust_universal (T : Tree) (w : Addr → ℕ) (r : ℕ) :
    (∀ e, valid T e → ∀ f, valid T f → e ≠ f → r ≤ separation T w e f) ↔
    ∀ q ∈ sites T, r ≤ w q := by
  exact QuartetPlacement.robust_universal T w r

/-- Theorem 4. -/
theorem triple_capacity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a+b+c ≤ a*b*c+2 := by
  exact QuartetPlacement.triple_capacity a b c ha hb hc

/-- Theorem 4. -/
theorem batch_distance {m : ℕ} (T : Tree) (queries : Fin m → Addr)
    (ok : ∀ i, queries i ∈ sites T) (e f : Addr) :
    hamming (fun i => reply (queries i) e) (fun i => reply (queries i) f) =
      separation T (fun q => (Finset.univ.filter (fun i => queries i = q)).card) e f := by
  exact QuartetPlacement.batch_distance T queries ok e f

/-- Theorem 4. -/
theorem balls_overlap {m : ℕ} (a b : Fin m → Option Bool) (t : ℕ) :
    (∃ w, hamming a w ≤ t ∧ hamming b w ≤ t) ↔ hamming a b ≤ 2*t := by
  exact QuartetPlacement.balls_overlap a b t

end QuartetPlacementChallenge
