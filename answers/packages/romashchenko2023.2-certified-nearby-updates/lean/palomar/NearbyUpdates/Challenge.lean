import Mathlib

set_option autoImplicit false

open scoped NNRat

namespace NearbyUpdatesChallenge

abbrev Weight := ℚ≥0
abbrev Word := List ℕ
abbrev Matrix := ℕ → ℕ → Weight
abbrev Cut := Word × ℕ

inductive Mode where
  | all | common | born
  deriving DecidableEq

def words (sigma : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | h+1 => (Finset.range sigma).biUnion fun a =>
      (words sigma h).image (List.cons a)

def score (P : Matrix) (j : ℕ) : Word → Weight
  | [] => 1
  | a :: w => P j a * score P (j+1) w

def next (mode : Mode) (p : Weight) : Mode :=
  match mode with
  | .all => .all
  | .common => .common
  | .born => if p = 0 then .all else .born

def letterWeight (mode : Mode) (p q : Weight) : Weight :=
  match mode with
  | .common => if p = 0 then 0 else q
  | _ => q

def terminal : Mode → Weight
  | .born => 0
  | _ => 1

def pathScore (P Q : Matrix) (j : ℕ) (mode : Mode) : Word → Weight
  | [] => terminal mode
  | a :: w => letterWeight mode (P j a) (Q j a) *
      pathScore P Q (j+1) (next mode (P j a)) w

def qualifies (mode : Mode) (p : Weight) : Prop :=
  match mode with
  | .all => True
  | .common => p ≠ 0
  | .born => p = 0

def semantic (mode : Mode) (p q : Weight) : Weight :=
  match mode with
  | .all => q
  | .common => if p = 0 then 0 else q
  | .born => if p = 0 then q else 0

/-- Three values per suffix; a tabulation computes all modes together. -/
def bound (P Q : Matrix) (sigma : ℕ) : ℕ → ℕ → Mode → Weight
  | _, 0, mode => terminal mode
  | j, h+1, mode =>
      let rest := bound P Q sigma (j+1) h
      (Finset.range sigma).sup fun a =>
        letterWeight mode (P j a) (Q j a) * rest (next mode (P j a))

/-- Exact branch-and-bound; no supplied correctness oracle or cache. -/
def enumerate (P Q : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Mode → Finset Word
  | j, 0, c, mode =>
      if c * bound P Q sigma j 0 mode ≤ eps then ∅ else {[]}
  | j, h+1, c, mode =>
      if c * bound P Q sigma j (h+1) mode ≤ eps then ∅ else
      (Finset.range sigma).biUnion fun a =>
        (enumerate P Q sigma eps (j+1) h
          (c * letterWeight mode (P j a) (Q j a)) (next mode (P j a))).image
          (List.cons a)

def visits (P Q : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Mode → ℕ
  | j, 0, c, mode => 1
  | j, h+1, c, mode =>
      if c * bound P Q sigma j (h+1) mode ≤ eps then 1 else
      1 + ∑ a ∈ Finset.range sigma,
        visits P Q sigma eps (j+1) h
          (c * letterWeight mode (P j a) (Q j a)) (next mode (P j a))

def prependCut (a : ℕ) (b : Cut) : Cut := (a :: b.1, b.2)

/-- The rejected leaves retained during the original enumeration. -/
def frontier (P : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Finset Cut
  | j, 0, c =>
      if c * bound P P sigma j 0 .all ≤ eps then {([],0)} else ∅
  | j, h+1, c =>
      if c * bound P P sigma j (h+1) .all ≤ eps then {([],h+1)} else
      (Finset.range sigma).biUnion fun a =>
        (frontier P sigma eps (j+1) h (c * P j a)).image (prependCut a)

def cutWords (sigma : ℕ) (b : Cut) : Finset Word :=
  (words sigma b.2).image fun w => b.1 ++ w

def cutBound (P : Matrix) (sigma j : ℕ) (b : Cut) : Weight :=
  score P j b.1 * bound P P sigma (j+b.1.length) b.2 .all

def ratioColumn (P Q : Matrix) (sigma j : ℕ) : Weight :=
  ((Finset.range sigma).filter fun a => P j a ≠ 0).sup fun a => Q j a / P j a

def ratioProduct (P Q : Matrix) (sigma : ℕ) : ℕ → ℕ → Weight
  | _, 0 => 1
  | j, h+1 => ratioColumn P Q sigma j * ratioProduct P Q sigma (j+1) h

def risky (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Cut :=
  (frontier P sigma eps j h 1).filter fun b =>
    eps < ratioProduct P Q sigma j h * cutBound P sigma j b

def commonEntries (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Word :=
  (risky P Q sigma eps j h).biUnion fun b =>
    (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).image
      fun w => b.1 ++ w

def update (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Word :=
  ((enumerate P P sigma eps j h 1 .all).filter fun w => eps < score Q j w) ∪
    commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born

def changeFactor (P Q : Matrix) (changed : Finset ℕ) (j : ℕ) : Word → Weight
  | [] => 1
  | a :: w => (if j ∈ changed then Q j a / P j a else 1) *
      changeFactor P Q changed (j+1) w

def prefixClosure (S : Finset Word) : Finset Word :=
  S.biUnion fun w => (Finset.range (w.length+1)).image fun d => w.take d

def mergedScore (P : Matrix) (starts : Finset ℕ) (w : Word) : Weight :=
  starts.sup fun j => score P j w

def half : Weight := 1 / 2

def uniform : Matrix := fun _ a => if a < 2 then half else 0

def perturbed (delta : Weight) : Matrix := fun i a =>
  if i = 0 then
    if a = 0 then half+delta else if a = 1 then half-delta else 0
  else uniform i a

theorem lt_finset_sup {α : Type*} (s : Finset α) (f : α → Weight) (t : Weight) :
    t < s.sup f ↔ ∃ a ∈ s, t < f a := by
  sorry

theorem mul_finset_sup {α : Type*} (s : Finset α) (f : α → Weight) (c : Weight) :
    c * s.sup f = s.sup (fun a => c * f a) := by
  sorry

theorem mem_words_succ (sigma h a : ℕ) (w : Word) :
    a :: w ∈ words sigma (h+1) ↔ a < sigma ∧ w ∈ words sigma h := by
  sorry

theorem words_length (sigma h : ℕ) (w : Word) (hw : w ∈ words sigma h) :
    w.length = h := by
  sorry

theorem cons_union_card (sigma : ℕ) (sets : ℕ → Finset Word) :
    ((Finset.range sigma).biUnion fun a => (sets a).image (List.cons a)).card =
      ∑ a ∈ Finset.range sigma, (sets a).card := by
  sorry

theorem words_card (sigma h : ℕ) : (words sigma h).card = sigma^h := by
  sorry

theorem score_append (P : Matrix) (j : ℕ) (u v : Word) :
    score P j (u++v) = score P j u * score P (j+u.length) v := by
  sorry

theorem path_semantic (P Q : Matrix) (j : ℕ) (mode : Mode) (w : Word) :
    pathScore P Q j mode w = semantic mode (score P j w) (score Q j w) := by
  sorry

theorem path_threshold (P Q : Matrix) (j : ℕ) (mode : Mode) (w : Word)
    (eps c : Weight) :
    eps < c * pathScore P Q j mode w ↔
      qualifies mode (score P j w) ∧ eps < c * score Q j w := by
  sorry

theorem bound_exact (P Q : Matrix) (sigma j h : ℕ) (mode : Mode) (eps c : Weight) :
    eps < c * bound P Q sigma j h mode ↔
      ∃ w ∈ words sigma h, eps < c * pathScore P Q j mode w := by
  sorry

theorem path_le_bound (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (w : Word) (hw : w ∈ words sigma h) :
    pathScore P Q j mode w ≤ bound P Q sigma j h mode := by
  sorry

theorem enumerate_exact (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) (w : Word) :
    w ∈ enumerate P Q sigma eps j h c mode ↔
      w ∈ words sigma h ∧ eps < c * pathScore P Q j mode w := by
  sorry

theorem enumerate_probability (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) (w : Word) :
    w ∈ enumerate P Q sigma eps j h c mode ↔
      w ∈ words sigma h ∧ qualifies mode (score P j w) ∧ eps < c * score Q j w := by
  sorry

theorem enumerate_nonempty (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) (hlive : eps < c * bound P Q sigma j h mode) :
    (enumerate P Q sigma eps j h c mode).Nonempty := by
  sorry

theorem search_probe_bound (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) :
    visits P Q sigma eps j h c mode ≤
      1 + sigma * h * (enumerate P Q sigma eps j h c mode).card := by
  sorry

theorem score_le_bound (P : Matrix) (sigma j h : ℕ) (w : Word)
    (hw : w ∈ words sigma h) : score P j w ≤ bound P P sigma j h .all := by
  sorry

theorem cut_score_le (P : Matrix) (sigma j : ℕ) (b : Cut) (w : Word)
    (hw : w ∈ cutWords sigma b) : score P j w ≤ cutBound P sigma j b := by
  sorry

theorem frontier_partition (P : Matrix) (sigma j h : ℕ) (eps c : Weight) (w : Word) :
    (∃ b ∈ frontier P sigma eps j h c, w ∈ cutWords sigma b) ↔
      w ∈ words sigma h ∧ c * score P j w ≤ eps := by
  sorry

theorem frontier_bound (P : Matrix) (sigma j h : ℕ) (eps c : Weight) (b : Cut)
    (hb : b ∈ frontier P sigma eps j h c) : c * cutBound P sigma j b ≤ eps := by
  sorry

theorem frontier_disjoint (P : Matrix) (sigma j h : ℕ) (eps c : Weight)
    (b d : Cut) (hb : b ∈ frontier P sigma eps j h c)
    (hd : d ∈ frontier P sigma eps j h c) (w : Word)
    (hwb : w ∈ cutWords sigma b) (hwd : w ∈ cutWords sigma d) : b = d := by
  sorry

theorem frontier_card_le_visits (P : Matrix) (sigma j h : ℕ) (eps c : Weight) :
    (frontier P sigma eps j h c).card ≤ visits P P sigma eps j h c .all := by
  sorry

theorem frontier_storage_bound (P : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (frontier P sigma eps j h 1).card ≤
      1 + sigma*h*(enumerate P P sigma eps j h 1 .all).card := by
  sorry

theorem ratio_domination (P Q : Matrix) (sigma j h : ℕ) (w : Word)
    (hw : w ∈ words sigma h) (hp : score P j w ≠ 0) :
    score Q j w ≤ ratioProduct P Q sigma j h * score P j w := by
  sorry

theorem risky_prefix_nonzero (P Q : Matrix) (sigma j h : ℕ) (eps : Weight)
    (b : Cut) (hb : b ∈ risky P Q sigma eps j h) : score P j b.1 ≠ 0 := by
  sorry

theorem common_entries_exact (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) (w : Word) :
    w ∈ commonEntries P Q sigma eps j h ↔
      w ∈ words sigma h ∧ score P j w ≠ 0 ∧ score P j w ≤ eps ∧ eps < score Q j w := by
  sorry

theorem update_exact (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) (w : Word) :
    w ∈ update P Q sigma eps j h ↔ w ∈ words sigma h ∧ eps < score Q j w := by
  sorry

theorem no_risky_blocks (P Q : Matrix) (sigma j h : ℕ) (eps : Weight)
    (hsafe : ratioProduct P Q sigma j h *
      (frontier P sigma eps j h 1).sup (cutBound P sigma j) ≤ eps) :
    risky P Q sigma eps j h = ∅ := by
  sorry

theorem risk_threshold_monotone (R eps x y : Weight) (hxy : x ≤ y)
    (hx : eps < R*x) : eps < R*y := by
  sorry

theorem no_entrant_certificate (P Q : Matrix) (sigma j h : ℕ) (eps : Weight)
    (hsafe : ratioProduct P Q sigma j h *
      (frontier P sigma eps j h 1).sup (cutBound P sigma j) ≤ eps)
    (hborn : bound P Q sigma j h .born ≤ eps) :
    update P Q sigma eps j h =
      (enumerate P P sigma eps j h 1 .all).filter (fun w => eps < score Q j w) := by
  sorry

theorem changed_column_rescore (P Q : Matrix) (changed : Finset ℕ)
    (heq : ∀ i a, i ∉ changed → Q i a = P i a) (j : ℕ) (w : Word)
    (hp : score P j w ≠ 0) :
    score Q j w = score P j w * changeFactor P Q changed j w := by
  sorry

theorem maximum_over_windows (P Q : Matrix) (sigma h : ℕ) (eps : Weight)
    (starts : Finset ℕ) (w : Word) (hw : w ∈ words sigma h) :
    eps < mergedScore Q starts w ↔ ∃ j ∈ starts, w ∈ update P Q sigma eps j h := by
  sorry

theorem updated_maximum_score (P Q : Matrix) (sigma h : ℕ) (eps : Weight)
    (starts : Finset ℕ) (w : Word) (hw : w ∈ words sigma h)
    (hlive : eps < mergedScore Q starts w) :
    (starts.filter fun j => w ∈ update P Q sigma eps j h).sup (fun j => score Q j w) =
      mergedScore Q starts w := by
  sorry

theorem frontier_shape (P : Matrix) (sigma j h : ℕ) (eps c : Weight) (b : Cut)
    (hb : b ∈ frontier P sigma eps j h c) : b.1.length + b.2 = h := by
  sorry

theorem common_card_sum (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (commonEntries P Q sigma eps j h).card =
      ∑ b ∈ risky P Q sigma eps j h,
        (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).card := by
  sorry

theorem common_probe_bound (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (∑ b ∈ risky P Q sigma eps j h,
      visits P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common) ≤
      (risky P Q sigma eps j h).card + sigma*h*(commonEntries P Q sigma eps j h).card := by
  sorry

theorem new_entries_exact (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) (w : Word) :
    w ∈ commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born ↔
      w ∈ words sigma h ∧ score P j w ≤ eps ∧ eps < score Q j w := by
  sorry

theorem new_entries_card (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born).card =
      (commonEntries P Q sigma eps j h).card +
        (enumerate P Q sigma eps j h 1 .born).card := by
  sorry

theorem update_parts_disjoint (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    Disjoint ((enumerate P P sigma eps j h 1 .all).filter (fun w => eps < score Q j w))
      (commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born) ∧
    Disjoint (commonEntries P Q sigma eps j h) (enumerate P Q sigma eps j h 1 .born) := by
  sorry

theorem total_entrant_probe_bound (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (∑ b ∈ risky P Q sigma eps j h,
      visits P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common) +
      visits P Q sigma eps j h 1 .born ≤
      (risky P Q sigma eps j h).card + 1 + sigma*h*
        (commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born).card := by
  sorry

theorem uniform_score (j h : ℕ) (w : Word) (hw : w ∈ words 2 h) :
    score uniform j w = half^h := by
  sorry

theorem perturbed_suffix (delta : Weight) (j h : ℕ) (hj : 0 < j)
    (w : Word) (hw : w ∈ words 2 h) : score (perturbed delta) j w = half^h := by
  sorry

theorem uniform_columns (i : ℕ) : ∑ a ∈ Finset.range 2, uniform i a = 1 := by
  sorry

theorem perturbed_columns (delta : Weight) (hd : delta ≤ half) (i : ℕ) :
    ∑ a ∈ Finset.range 2, perturbed delta i a = 1 := by
  sorry

theorem perturbed_positive (delta : Weight) (hd : delta < half) (i a : ℕ)
    (ha : a < 2) : 0 < perturbed delta i a := by
  sorry

theorem perturbation_distance (delta : Weight) (hd : delta ≤ half) (i a : ℕ) :
    |(perturbed delta i a : ℚ) - (uniform i a : ℚ)| ≤ (delta : ℚ) := by
  sorry

theorem uniform_list_empty (h : ℕ) :
    enumerate uniform uniform 2 (half^h) 0 h 1 .all = ∅ := by
  sorry

theorem perturbed_list (delta : Weight) (hd : 0 < delta) (n : ℕ) :
    update uniform (perturbed delta) 2 (half^(n+1)) 0 (n+1) =
      (words 2 n).image (List.cons 0) := by
  sorry

theorem exponential_changes (delta : Weight) (hd : 0 < delta) (n : ℕ) :
    (enumerate uniform uniform 2 (half^(n+1)) 0 (n+1) 1 .all).card = 0 ∧
      (update uniform (perturbed delta) 2 (half^(n+1)) 0 (n+1)).card = 2^n := by
  sorry
end NearbyUpdatesChallenge
