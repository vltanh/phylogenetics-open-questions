module
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace QuartetPlacement

/-- Root at the attachment of an old anchor leaf. The incoming root edge is
the pendant edge of the anchor. Each node of this full tree denotes an edge. -/
inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq, Repr

abbrev Addr := List Bool

def valid : Tree → Addr → Prop
  | _, [] => True
  | .leaf, _::_ => False
  | .fork l r, b::bs => valid (if b then r else l) bs

def site : Tree → Addr → Prop
  | .leaf, _ => False
  | .fork _ _, [] => True
  | .fork l r, b::bs => site (if b then r else l) bs

/-- A ternary response. None means the anchor-side component. -/
def reply : Addr → Addr → Option Bool
  | [], e => e.head?
  | _::_, [] => none
  | a::q, b::e => if a=b then reply q e else none

def endpoint (T : Tree) (e q : Addr) : Prop :=
  (site T e ∧ q=e) ∨ ∃ b, e=q++[b]

def certifies (T : Tree) (Q : Addr → Prop) (e : Addr) : Prop :=
  ∀ f, valid T f → (∀ q, Q q → reply q e = reply q f) → e=f

def sites : Tree → Finset Addr
  | .leaf => ∅
  | .fork l r => insert [] (((sites l).image (false :: ·)) ∪ ((sites r).image (true :: ·)))

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

/-- Number of disagreements in a query batch with the specified site multiplicities. -/
def separation (T : Tree) (w : Addr → ℕ) (e f : Addr) : ℕ :=
  ∑ q ∈ sites T, if reply q e = reply q f then 0 else w q

/-- Count eligible target edges in a rooted branch. -/
def count : Tree → (Addr → Bool) → ℕ
  | .leaf, w => (w []).toNat
  | .fork l r, w => (w []).toNat + count l (fun p => w (false::p)) +
      count r (fun p => w (true::p))

/-- Sizes of the three direction classes at a query, using the eligible
edges outside the current rooted branch as an accumulator. -/
def buckets : Tree → (Addr → Bool) → ℕ → Addr → ℕ × ℕ × ℕ
  | .leaf, _, _, _ => (0,0,0)
  | .fork l r, w, out, [] =>
    (out + (w []).toNat, count l (fun p => w (false::p)), count r (fun p => w (true::p)))
  | .fork l r, w, out, false::p =>
    buckets l (fun s => w (false::s)) (out + (w []).toNat + count r (fun s => w (true::s))) p
  | .fork l r, w, out, true::p =>
    buckets r (fun s => w (true::s)) (out + (w []).toNat + count l (fun s => w (false::s))) p

def balanced (h : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  v.1 ≤ h ∧ v.2.1 ≤ h ∧ v.2.2 ≤ h

/-- Hamming distance between two lists of ternary answers indexed by query occurrence. -/
def hamming {m : ℕ} (a b : Fin m → Option Bool) : ℕ :=
  (Finset.univ.filter (fun i => a i ≠ b i)).card

end QuartetPlacement
-- END SHARED DEFINITIONS

namespace QuartetPlacementChallenge
open QuartetPlacement

/-- Theorem 1. -/
theorem balanced_query (T : Tree) (w : Addr → Bool) (m : ℕ) (hm : m = count T w)
    (large : 2 ≤ m) : ∃ q, site T q ∧ balanced ((m+1)/2) (buckets T w 0 q) := by
  sorry

/-- Theorem 1. -/
theorem adjacent_detect (q p : Addr) (b : Bool) :
    reply q p ≠ reply q (p++[b]) ↔ q=p := by
  sorry

/-- Theorem 2. -/
theorem certificate_iff (T : Tree) (Q : Addr → Prop) (e : Addr) (h : valid T e) :
    certifies T Q e ↔ ∀ q, endpoint T e q → Q q := by
  sorry

/-- Theorem 3. -/
theorem universal_iff (T : Tree) (Q : Addr → Prop) :
    (∀ e, valid T e → certifies T Q e) ↔ ∀ q ∈ sites T, Q q := by
  sorry

/-- Theorem 3. -/
theorem site_count (T : Tree) : (sites T).card + 1 = leaves T := by
  sorry

/-- Theorem 4. -/
theorem robust_certificate (T : Tree) (w : Addr → ℕ) (e : Addr) (r : ℕ)
    (he : valid T e) :
    (∀ f, valid T f → e ≠ f → r ≤ separation T w e f) ↔
    ∀ q, endpoint T e q → r ≤ w q := by
  sorry

/-- Theorem 4. -/
theorem robust_universal (T : Tree) (w : Addr → ℕ) (r : ℕ) :
    (∀ e, valid T e → ∀ f, valid T f → e ≠ f → r ≤ separation T w e f) ↔
    ∀ q ∈ sites T, r ≤ w q := by
  sorry

/-- Theorem 4. -/
theorem triple_capacity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a+b+c ≤ a*b*c+2 := by
  sorry

/-- Theorem 4. -/
theorem batch_distance {m : ℕ} (T : Tree) (queries : Fin m → Addr)
    (ok : ∀ i, queries i ∈ sites T) (e f : Addr) :
    hamming (fun i => reply (queries i) e) (fun i => reply (queries i) f) =
      separation T (fun q => (Finset.univ.filter (fun i => queries i = q)).card) e f := by
  sorry

/-- Theorem 4. -/
theorem balls_overlap {m : ℕ} (a b : Fin m → Option Bool) (t : ℕ) :
    (∃ w, hamming a w ≤ t ∧ hamming b w ≤ t) ↔ hamming a b ≤ 2*t := by
  sorry

end QuartetPlacementChallenge
