module

public import LevelTwoMarkers

@[expose] public section

namespace LevelTwoMarkersChallenge

open LevelTwoMarkers

theorem projection_preserves_arc_concatenation {L : Type}
    (keep : L → Bool) (a b : List L) :
    projectSide keep (a ++ b) = projectSide keep a ++ projectSide keep b := by
  exact LevelTwoMarkers.projection_preserves_arc_concatenation keep a b

theorem omitted_adjacent_swap_is_invisible {L : Type}
    (keep : L → Bool) (before after : List L) (x y : L)
    (missing : keep x = false ∨ keep y = false) :
    projectSide keep (before ++ [x, y] ++ after) =
      projectSide keep (before ++ [y, x] ++ after) := by
  exact LevelTwoMarkers.omitted_adjacent_swap_is_invisible keep before after x y missing

theorem all_adjacent_comparisons_fix_permutation {n : ℕ}
    (order : Equiv.Perm (Fin n))
    (compare : ∀ i j : Fin n, i.val + 1 = j.val → order i < order j) :
    order = Equiv.refl (Fin n) := by
  exact LevelTwoMarkers.all_adjacent_comparisons_fix_permutation order compare

theorem query_cover_requires_pairs {L Q : Type} [DecidableEq L] [Fintype Q]
    (queries : Q → Finset L) (taxa : Finset L) (small : ∀ q, (queries q).card ≤ 4)
    (pairs : ∀ pair ∈ eligiblePairs taxa, ∃ q, pair ∈ eligiblePairs (queries q)) :
    Nat.choose taxa.card 2 ≤ 6 * Fintype.card Q := by
  exact LevelTwoMarkers.query_cover_requires_pairs queries taxa small pairs

theorem sink_survives {V : Type} (G H : LevelTwoMarkers.Digraph V) (A B : Set V) (r v z : V)
    (hAB : Disjoint A B) (ha : r ∉ A) (hb : r ∉ B) (hn : z ≠ v)
    (hs : SplitRoutes G A B r v) (hz : Route G {w | w ≠ v} z r)
    (hd : Relation.ReflTransGen (Reduce r v z) G H) :
    ∃ a b, a ≠ b ∧ H a v ∧ H b v := by
  exact LevelTwoMarkers.sink_survives G H A B r v z hAB ha hb hn hs hz hd

theorem seed_search {L K : Type} (a v : L) (xs : List L) (valid : K → Prop)
    (test : L → L → K ⊕ L) (scan : L → L → Option K) (hv : v ∈ a :: xs)
    (ht : ∀ i j, Sum.elim valid (fun x => (i = v ∨ j = v) → x = v) (test i j))
    (hs : ∀ x k, scan v x = some k → valid k)
    (hx : ∃ x ∈ a :: xs, scan v x ≠ none) :
    (∃ k, (discover test scan a xs).1 = some k ∧ valid k) ∧
    (discover test scan a xs).2 ≤ 2 * xs.length + 1 := by
  exact LevelTwoMarkers.seed_search a v xs valid test scan hv ht hs hx

theorem pair_rank {L : Type} [DecidableEq L] (xs : List L) (x y : L)
    (hn : xs.Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    projectSide (comparisonPair x y) xs = [x,y] ↔ xs.idxOf x ≤ xs.idxOf y := by
  exact LevelTwoMarkers.pair_rank xs x y hn hx hy hne

theorem arc_identification (kind : Shape) : Function.Injective (sideView kind) := by
  exact LevelTwoMarkers.arc_identification kind

theorem replay_sort {L : Type} (cmp alt : L → L → Bool) (d : ℕ) (xs : List L)
    (h : ∀ p ∈ (tracedSort cmp d xs).2, alt p.1 p.2 = cmp p.1 p.2) :
    tracedSort alt d xs = tracedSort cmp d xs := by
  exact LevelTwoMarkers.replay_sort cmp alt d xs h

theorem trinet_assembly {L : Type} [DecidableEq L] (kind : Shape) (xs : List L)
    (R : Words L) (locate : L → ℕ × Bool) (cmp : Side → L → L → Bool)
    (hm : DistinctSides xs R) (h : Reads kind R locate cmp) :
    (∀ i, (assemble kind xs locate cmp i).1 = R i) ∧
    ∑ i, (assemble kind xs locate cmp i).2.length ≤ xs.length * (xs.length.log2 + 1) := by
  exact LevelTwoMarkers.trinet_assembly kind xs R locate cmp hm h

theorem unseeded_assembly {L K : Type} [DecidableEq L]
    (a v : L) (xs : List L) (valid : K → Prop)
    (test : L → L → K ⊕ L) (scan : L → L → Option K) (hv : v ∈ a :: xs)
    (ht : ∀ i j, Sum.elim valid (fun x => (i = v ∨ j = v) → x = v) (test i j))
    (hs : ∀ x k, scan v x = some k → valid k)
    (hx : ∃ x ∈ a :: xs, scan v x ≠ none)
    (kind : K → Shape) (labels : K → List L) (R : K → Words L)
    (locate : K → L → ℕ × Bool) (cmp : K → Side → L → L → Bool)
    (hk : ∀ k, valid k → (labels k).length ≤ (a :: xs).length ∧
      DistinctSides (labels k) (R k) ∧ Reads (kind k) (R k) (locate k) (cmp k)) :
    let n := (a :: xs).length
    ∃ k, (discover test scan a xs).1 = some k ∧ valid k ∧
      (∀ i, (assemble (kind k) (labels k) (locate k) (cmp k) i).1 = R k i) ∧
      (discover test scan a xs).2 + 2 * (labels k).length +
        ∑ i, (assemble (kind k) (labels k) (locate k) (cmp k) i).2.length ≤
          n * (n.log2 + 5) := by
  exact LevelTwoMarkers.unseeded_assembly a v xs valid test scan hv ht hs hx kind labels R locate cmp hk

theorem trace_failure {Ω Q : Type} [Fintype Ω] {k : ℕ}
    (p : Fin k → Ω → ℝ) (z : Q → Fin k → Ω → Option Bool)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (ρ η : ℝ) (he : 0 ≤ η) (T : Finset Q)
    (h : ∀ q ∈ T, ∀ i, Reliable (p i) (z q i) ρ η)
    (success : (Fin k → Ω) → Prop)
    (hs : ∀ x, (∀ q ∈ T, voteCount (fun i => z q i (x i)) false <
      voteCount (fun i => z q i (x i)) true) → success x) :
    failureMass p success ≤ T.card * (1 - 2*ρ*η^2)^k := by
  exact LevelTwoMarkers.trace_failure p z hp ht ρ η he T h success hs

theorem panel_iff {L Q : Type} [DecidableEq L] (B : Finset L)
    (queries : Q → Finset L) : Separates B queries ↔ Covers B queries := by
  exact LevelTwoMarkers.panel_iff B queries

theorem panel_bound {L Q : Type} [DecidableEq L] [Fintype Q] (B : Finset L)
    (queries : Q → Finset L) (k : ℕ) (small : ∀ i, (queries i).card ≤ k + 1)
    (hs : Separates B queries) :
    Nat.choose B.card 2 ≤ Nat.choose k 2 * Fintype.card Q := by
  exact LevelTwoMarkers.panel_bound B queries k small hs

theorem vote_replacements {k t : ℕ} (u v : Fin k → Option Bool)
    (hd : (Finset.univ.filter fun i => u i ≠ v i).card ≤ t)
    (hg : voteCount u false + 2*t < voteCount u true) :
    voteCount v false < voteCount v true := by
  exact LevelTwoMarkers.vote_replacements u v hd hg

theorem robust_trace {Ω Q : Type} [Fintype Ω] {k : ℕ}
    (p : Fin k → Ω → ℝ) (z : Q → Fin k → Ω → Option Bool)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (u : Q → ℝ) (hu : ∀ q, 0 ≤ u q) (t : Q → ℕ) (T : Finset Q)
    (success : (Fin k → Ω) → Prop)
    (hs : ∀ x, (∀ q ∈ T, voteCount (fun i => z q i (x i)) false + 2*t q <
      voteCount (fun i => z q i (x i)) true) → success x) :
    failureMass p success ≤ ∑ q ∈ T, (1+2*u q)^(2*t q) * ∏ i,
      (1 + 2*u q*voteMass (p i) (z q i) false -
        (2*u q/(1+2*u q))*voteMass (p i) (z q i) true) := by
  exact LevelTwoMarkers.robust_trace p z hp ht u hu t T success hs

end LevelTwoMarkersChallenge
