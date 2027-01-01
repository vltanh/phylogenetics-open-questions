module

public import EditRadius.Cuts
public import EditRadius.Strings
public import EditRadius.Distance
public import EditRadius.Matching
public import EditRadius.Discard
public import EditRadius.Densities
public import EditRadius.Floor
public import EditRadius.Extreme
public import EditRadius.Powers
public import EditRadius.Simple
public import EditRadius.Independent
public import EditRadius.Ties
public import EditRadius.Signal
public import EditRadius.Scripts
public import EditRadius.Layer
public import EditRadius.Sizes
public import EditRadius.Length
public import EditRadius.Explore
public import EditRadius.Advice
public import EditRadius.Feasible
public import EditRadius.Center
public import EditRadius.Arrangement
public import EditRadius.Clean
public import EditRadius.NodeWeights
public import EditRadius.MedianSearch
public import EditRadius.Slices
public import EditRadius.Schedule
public import EditRadius.Quiet
public import EditRadius.Span
public import EditRadius.Segments
public import EditRadius.Address
public import EditRadius.Repeat
public import EditRadius.Echo
public import EditRadius.Run
public import EditRadius.Common
public import EditRadius.Boundary
public import EditRadius.Sections
public import EditRadius.Bookends
public import EditRadius.Bisect
public import EditRadius.Clear
public import EditRadius.Subscript
public import EditRadius.Saving
public import EditRadius.Outside
public import EditRadius.OutsideCuts
public import EditRadius.Erase
public import EditRadius.Translated
public import EditRadius.PeriodSpan
public import EditRadius.Relocate
public import EditRadius.Box
public import EditRadius.Carve
public import EditRadius.Charge
public import EditRadius.Float
public import EditRadius.RoundBox
public import EditRadius.Origin
public import EditRadius.WindowSymbol
public import EditRadius.Emission
public import EditRadius.Paint
public import EditRadius.Visibility
public import EditRadius.Gaps
public import EditRadius.Coupled
public import EditRadius.Pinning
public import EditRadius.Blocks
public import EditRadius.Breaks
public import EditRadius.PrivateBlock
public import EditRadius.Reduce
public import EditRadius.Colors
public import EditRadius.Motion
public import EditRadius.Framing
public import EditRadius.Shift
public import EditRadius.Stages
public import EditRadius.MovingStage
public import EditRadius.Order
public import EditRadius.Rolling
public import EditRadius.Transfer
public import EditRadius.CenterCost
public import EditRadius.Main
public import EditRadius.Minimum
public import EditRadius.EligibleCount
public import EditRadius.Far
public import EditRadius.Eligible
public import EditRadius.Lists
public import EditRadius.Space
public import EditRadius.Starts
public import EditRadius.Placement
public import EditRadius.Occurrence
public import EditRadius.Atoms
public import EditRadius.Explicit
public import EditRadius.Margins
public import EditRadius.Tiling
public import EditRadius.Mobile
public import EditRadius.Interior
public import EditRadius.Cover
public import EditRadius.Draw
public import EditRadius.Index
public import EditRadius.LayoutOf
public import EditRadius.Fits
public import EditRadius.Backward
public import EditRadius.Piece
public import EditRadius.Single
public import EditRadius.Logging
public import EditRadius.Stitch
public import EditRadius.Assemble
public import EditRadius.FullSplit
public import EditRadius.Away
public import EditRadius.MedCost
public import EditRadius.Alphabet
public import EditRadius.Realize
public import EditRadius.Median
public import EditRadius.Coding
public import EditRadius.Corpus
public import EditRadius.HardRadius
public import EditRadius.Hardness
public import EditRadius.Caps
public import EditRadius.Packing
public import EditRadius.Prune
public import EditRadius.Represent
public import EditRadius.Types
public import EditRadius.Universal
public import EditRadius.Family
public import EditRadius.Rounds
public import EditRadius.Subfamily
public import EditRadius.Binary
public import EditRadius.BitCost
public import EditRadius.BitWindow
public import EditRadius.Oppose
public import EditRadius.Obstruction
public import EditRadius.Insertion
public import EditRadius.Scan
public import EditRadius.Traversal
public import EditRadius.Certificate
public import EditRadius.Direct

@[expose] public noncomputable section

open EditRadius

namespace EditRadiusChallenge

open Finset

theorem zero_displacement (f : ℕ → ℕ) (a b l D : ℕ) (lo : a ≤ b+D) (hi : b ≤ a+D)
    (aper : ∀ p, 0 < p → p ≤ D → ¬windowPeriod f a l p)
    (matchRun : ∀ i < l, f (a+i) = f (b+i)) : a = b := by
  exact @EditRadius.zero_displacement f a b l D lo hi aper matchRun

theorem period_cut (f : ℕ → ℕ) (a b p : ℕ) (cyc : primitivePeriod f p)
    (matchRun : ∀ i < 2*p, f (a+i) = f (b+i)) :
    ∃ j < p, (a+j)%p = 0 ∧ (b+j)%p = 0 := by
  exact @EditRadius.period_cut f a b p cyc matchRun

theorem median_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, choiceBudget k V G l x := by
  exact @EditRadius.median_reduction k V G hv

theorem median_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    l = k+1 ∧ ∀ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) ≤ k+1 := by
  exact @EditRadius.median_radius k V G hv l x opt

theorem distinct_rows (m : ℕ) (h : 3 ≤ m) (r s : Row)
    (same : ∀ i < m, rowText r i = rowText s i) : r = s := by
  exact @EditRadius.distinct_rows m h r s same

theorem exact_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    ∃ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) = k+1 := by
  exact @EditRadius.exact_radius k V G hv l x opt

theorem lev_iff (s t : Word) (n : ℕ) : lev s t ≤ n ↔ Path n s t := by
  exact @EditRadius.lev_iff s t n

theorem length_tight (s t : Word) :
    s.length + lev s t = t.length ↔ s.Sublist t := by
  exact @EditRadius.length_tight s t

theorem matching_distance (code : Letter → ℕ) (inj : Function.Injective code)
    (l m : ℕ) (x y : Text) :
    edit l m x y = lev (spell code l x) (spell code m y) := by
  exact @EditRadius.matching_distance code inj l m x y

theorem choice_count (k : ℕ) (V : Finset ℕ) (G : Edges) (f : ℕ → ℕ)
    (hf : assignment (k+1) V f) :
    ballCount (k+1) (k+1) (choiceText f) (instanceRows k V G) =
      (k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f := by
  exact @EditRadius.choice_count k V G f hf

theorem discard_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k)
    (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, enoughRows k V G ≤ ballCount l (k+1) x (instanceRows k V G) := by
  exact @EditRadius.discard_reduction k V G hk hv

theorem diameter_bound {I : Type} [Fintype I] [Nonempty I] (T : I → Word) (d : ℕ)
    (diam : ∀ i j, lev (T i) (T j) ≤ d) (x : Word)
    (opt : ∀ y, ∑ i, lev x (T i) ≤ ∑ i, lev y (T i)) :
    ∀ i, lev x (T i) ≤ 2*d := by
  exact @EditRadius.diameter_bound I _ _ T d diam x opt

theorem group_support {I : Type} [Fintype I] (T : I → Word) (x y : Word)
    (opt : ∀ z, ∑ i, lev x (T i) ≤ ∑ i, lev z (T i))
    (A : Finset I) (g : ℕ) (pos : 0 < g) (cost : lev x y ≤ g)
    (far : ∀ i ∉ A, lev y (T i) + g ≤ lev x (T i)) :
    Fintype.card I ≤ 2*A.card := by
  exact @EditRadius.group_support I _ T x y opt A g pos cost far

theorem heavy_bound {I K : Type} [Fintype I] [DecidableEq K] (S : Finset I)
    (hn : S.Nonempty) (near : I → Finset K) (N : ℕ)
    (freq : ∀ i ∈ S, (near i).card ≤ N) (b : ℕ) (A : Finset K)
    (heavy : ∀ a ∈ A, S.card ≤ b * (S.filter fun i => a ∈ near i).card) :
    A.card ≤ b*N := by
  exact @EditRadius.heavy_bound I K _ _ S hn near N freq b A heavy

theorem adjacent_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E) :
    ∃ w : Count E → ℕ, mass w = p ∧
      ∀ c : Count E, bill w (sep p c) = p * Nat.dist (p*c.val) l := by
  exact @EditRadius.adjacent_weights E p l hp hl

theorem extreme_weights (E p l : ℕ) (hp : 0 < p) (g : Count E → ℕ)
    (hg : g 0 = l) :
    ∃ w, sideLaw p l g w := by
  exact @EditRadius.extreme_weights E p l hp g hg

theorem combine_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E)
    (g : Count E → ℕ) (hg : g 0 = l)
    (len : ∀ c, Nat.dist (p*c.val) l ≤ g c) :
    ∃ w, rounds (sep p) g w ∧ mass w ≤ 2*p^2*(E+1)^2 := by
  exact @EditRadius.combine_weights E p l hp hl g hg len

theorem power_weights (A U : Word) (E : ℕ) (hu : 0 < U.length)
    (len : A.length ≤ U.length*E) :
    ∃ w : Count E → ℕ,
      rounds (sep U.length) (fun c => lev A (copies U c.val)) w ∧
      mass w ≤ 2*U.length^2*(E+1)^2 := by
  exact @EditRadius.power_weights A U E hu len

theorem pair_count (k : ℕ) : (pairsOf k).card = k.choose 2 := by
  exact @EditRadius.pair_count k

theorem clique_iff (k : ℕ) (V : Finset ℕ) (G : Edges)
    (symm : ∀ i j, (i,j) ∈ G → (j,i) ∈ G)
    (irref : ∀ i, (i,i) ∉ G) :
    picked k V G ↔
      ∃ S ⊆ V, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i,j) ∈ G := by
  exact @EditRadius.clique_iff k V G symm irref

theorem joint_weights {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (d : ι → A → A → ℕ) (g w : ι → A → ℕ)
    (h : ∀ i, rounds (d i) (g i) (w i)) :
    mass (jointMass w) = ∏ i, mass (w i) ∧
    rounds (travel d) (penalty g) (jointMass w) := by
  exact @EditRadius.joint_weights ι A _ _ _ d g w h

theorem same_cost {A : Type} [Fintype A] [Nonempty A] (Z : A → Word)
    (d : A → A → ℕ) (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T Y : Word) (placement : ∀ c, lev Y (Z c) ≤ g c) :
    let B := upperCost Z g T
    let M := bill w (fun e => lev T (Z e))
    lev T Y ≤ B ∧ M ≤ mass w * B ∧
      (M = mass w * B → lev T Y = B) := by
  exact @EditRadius.same_cost A _ _ Z d g w law near T Y placement

theorem median_pivot {A I K : Type} [Fintype A] [Nonempty A] [Fintype I]
    [DecidableEq K] (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (X : Word) (placement : ∀ c, lev X (Z c) ≤ g c)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y)
    (C Q r : ℕ) (hg : ∀ c, g c ≤ C) (hw : mass w ≤ Q)
    (keys : I → Finset K) (parts : Finset K) (size : parts.card ≤ r)
    (exactAway : ∀ i, Disjoint parts (keys i) → upperCost Z g (T i) ≤ lev (T i) X)
    (hn : (activeRows Z g w T).Nonempty) :
    ∃ a ∈ parts,
      (activeRows Z g w T).card ≤
        2*C*Q*r*((activeRows Z g w T).filter fun i => a ∈ keys i).card := by
  exact @EditRadius.median_pivot A I K _ _ _ _ Z d g w law near T X placement opt C Q r hg hw keys parts size exactAway hn

theorem no_signal {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (he : activeRows Z g w T = ∅) (X Y : Word)
    (px : ∀ c, lev X (Z c) ≤ g c) (py : ∀ c, lev Y (Z c) ≤ g c) :
    ∀ i, lev (T i) X = lev (T i) Y := by
  exact @EditRadius.no_signal A I _ _ _ Z d g w law near T he X Y px py

theorem legal_sound (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    Path s.length W (write i W s) ∧
    (inside A W → inside A (write i W s)) := by
  exact @EditRadius.legal_sound W i A s h

theorem legal_complete (W X : Word) (i : ℕ) (A : Finset ℕ) (ha : inside A X) :
    ∃ s, legal (i+W.length) A i s ∧ write i W s = X ∧ s.length = lev W X := by
  exact @EditRadius.legal_complete W X i A ha

theorem census_length (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    (write i W s).length + (s.filter Event.read).length =
      W.length + (s.filter fun a => a.emit.isSome).length := by
  exact @EditRadius.census_length W i A s h

theorem layer_spec (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (K : Finset Key) (xs : List (Shape r)) :
    layer P r W A K 0 none xs ↔
      ∃ s, legal W.length A 0 s ∧ profile P r W none s = xs ∧
        K ⊆ traceKeys P 0 s := by
  exact @EditRadius.layer_spec P r W A K xs

theorem equal_output_length (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (s t : List Event) (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hp : profile P r W none s = profile P r W none t) :
    (write 0 W s).length = (write 0 W t).length := by
  exact @EditRadius.equal_output_length P r W A s t hs ht hp

theorem profile_count (r : ℕ) :
    Fintype.card (Shape r) = 4*(radix r)^7 := by
  exact @EditRadius.profile_count r

theorem key_count (P : Grid) (j : ℕ) (s : List Event) :
    (traceKeys P j s).card ≤ 3*s.length := by
  exact @EditRadius.key_count P j s

theorem query_count (P : Grid) (r : ℕ) (s : List Event) (hs : s.length ≤ 2*r) :
    (query P r s).card ≤ querySize r := by
  exact @EditRadius.query_count P r s hs

theorem reach {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (K : Finset κ) (ok : Finset κ → Prop) (d : ℕ) (bound : K.card ≤ d)
    (progress : ∀ J ⊆ K, ok J ∨ ∃ a ∈ moves J, a ∈ K ∧ a ∉ J) :
    ∃ J ∈ visits moves d ∅, ok J := by
  exact @EditRadius.reach κ _ moves K ok d bound progress

theorem visits_bound {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (B : ℕ) (arity : ∀ J, (moves J).card ≤ B) (d : ℕ) (J : Finset κ) :
    (visits moves d J).card ≤ (B+1)^d := by
  exact @EditRadius.visits_bound κ _ moves B arity d J

theorem codes_bound (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) :
    (codes α d).card ≤ (Fintype.card α + 1)^d := by
  exact @EditRadius.codes_bound α _ _ d

theorem advice_count {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r)) (J : Finset Key) :
    (advice T b t P r W A xs J).card ≤ (t+1)*querySize r := by
  exact @EditRadius.advice_count I _ T b t P r W A xs J

theorem arrange {q : ℕ} (U A : Fin q → Word) (E : ℕ) (X : Word)
    (Z : (Fin q → ℕ) → Word) (h : Layout U A univ X Z) :
    (∀ c, lev X (restrictTo Z E c) ≤ penalty (gapFee U A E) c) ∧
    (∀ c e, lev (restrictTo Z E c) (restrictTo Z E e) ≤ travel (jump U E) c e) := by
  exact @EditRadius.arrange q U A E X Z h

theorem clean_bound {I K : Type} (N : Node I K) (D E r : ℕ)
    (hf : fits N.U N.A D E r) (X T : Word) (h : cleanRow N X T r) :
    upperCost (restrictTo N.Z E) (penalty (gapFee N.U N.A E)) T ≤ lev T X := by
  exact @EditRadius.clean_bound I K N D E r hf X T h

theorem node_law {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) (hf : fits U A D E r) :
    rule U A D E r (weight U A D E r) ∧
    ∀ c, penalty (gapFee U A E) c ≤ maxFee D E r := by
  exact @EditRadius.node_law q U A D E r hf

theorem edge_last (W : Word) (r : ℕ) : edge W r (finalSeg W r + 1) = W.length := by
  exact @EditRadius.edge_last W r

theorem edge_step {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r k + B r ≤ edge W r (k+1) := by
  exact @EditRadius.edge_step W r k h

theorem edge_pair {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    ∀ p, 0 < p → p ≤ D r →
      ¬windowPeriod (glyph W) (edge W r k) (edge W r (k+2)-edge W r k) p := by
  exact @EditRadius.edge_pair W r k h

theorem cycle_spec {W : Word} {r k : ℕ} (h : edge W r k + B r < edge W r (k+1)) :
    cycleLen W r k ∈ shortPeriods W r (edge W r k) (edge W r (k+1)) := by
  exact @EditRadius.cycle_spec W r k h

theorem erase_span {W : Word} {A : Finset ℕ} {l m u z : List Event} {r a b : ℕ}
    (hs : legal W.length A 0 (l++m++u)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (ab : a ≤ b) (last : b ≤ finalSeg W r)
    (left : ∀ e ∈ l, seg W r e.pos + G r < a)
    (mid : ∀ e ∈ m, a ≤ seg W r e.pos ∧ seg W r e.pos ≤ b)
    (right : ∀ e ∈ u, b + G r < seg W r e.pos)
    (away : ∀ e ∈ z, seg W r e.pos + G r < a ∨ b + G r < seg W r e.pos)
    (opt : (l++m++u).length = lev W (write 0 W (l++m++u)))
    (size : (l++m++u).length ≤ r) (d : lev (write 0 W (l++m++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++u)) (write 0 W z) + m.length ≤
    lev (write 0 W (l++m++u)) (write 0 W z) := by
  exact @EditRadius.erase_span W A l m u z r a b hs hz sz ab last left mid right away opt size d

theorem transfer_distance {W : Word} {A : Finset ℕ} {r : ℕ} {s t z : List Event}
    (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (opt : s.length = lev W (write 0 W s)) (size : s.length ≤ r)
    (hp : profile (partitionGrid W r) r W none s = profile (partitionGrid W r) r W none t)
    (hk : traceKeys (partitionGrid W r) 0 s ∩ query (partitionGrid W r) r z ⊆
      traceKeys (partitionGrid W r) 0 t)
    (d : lev (write 0 W s) (write 0 W z) ≤ r) :
    lev (write 0 W t) (write 0 W z) ≤ lev (write 0 W s) (write 0 W z) := by
  exact @EditRadius.transfer_distance W A r s t z hs ht hz sz opt size hp hk d

theorem center_nodes {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (C : Finset I) :
    centerWork T b t r A C ≤ C.card*(4*(radix r)^7+1)^r*((t+1)*querySize r+1)^(3*r) := by
  exact @EditRadius.center_nodes I _ T b t r A C

theorem center_iff {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  exact @EditRadius.center_iff I _ T b t r A lengthOK bounds alphabet ha C hc

theorem center_alphabet {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, inside A X ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  exact @EditRadius.center_alphabet I _ T b t r A lengthOK bounds alphabet ha C hc

theorem eligible_count {I : Type} [Fintype I] [Nonempty I] (W : Word) (r : ℕ)
    (z : I → List Event) (sz : ∀ i, (z i).length ≤ r) :
    (eligibleSegments W r z).card ≤ segmentBound r := by
  exact @EditRadius.eligible_count I _ _ W r z sz

theorem median_segments {I : Type} [Fintype I] [Nonempty I] {W X : Word} {T : I → Word}
    {A : Finset ℕ} {r : ℕ} {s : List Event} {z : I → List Event}
    (opt : minimumSum T X) (dist : ∀ i, lev (T i) X ≤ r)
    (hs : optimumScript W X A s) (size : s.length ≤ r)
    (hz : ∀ i, optimumScript W (T i) A (z i)) (sz : ∀ i, (z i).length ≤ 2*r) :
    ∀ e ∈ s, seg W r e.pos ∈ eligibleSegments W r z := by
  exact @EditRadius.median_segments I _ _ W X T A r s z opt dist hs size hz sz

theorem template_bound (W : Word) (r : ℕ) (K A : Finset ℕ) (hk : K.card ≤ segmentBound r) :
    (listsOf (slotsOf W r K A) r).card ≤ templateBound r A.card := by
  exact @EditRadius.template_bound W r K A hk

theorem hits_count (r : ℕ) (z : List Event) (hz : z.length ≤ r) :
    (hitsAt r z).card ≤ hitBound r := by
  exact @EditRadius.hits_count r z hz

theorem greedy_sound {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : greedy W r J i ss = some xs) : placed W r J i ss xs := by
  exact @EditRadius.greedy_sound W r i J ss xs h

theorem greedy_complete {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) : ∃ ys, greedy W r J i ss = some ys := by
  exact @EditRadius.greedy_complete W r i J ss xs h

theorem median_nodes {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (insideT : ∀ i, inside A (T i)) (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    (medCandidates (T i₀) T A (2*d)).card ≤ medWork (T i₀) T A (2*d) ∧
    medWork (T i₀) T A (2*d) ≤ medBound (2*d) A.card := by
  exact @EditRadius.median_nodes I _ T A i₀ d insideT diam

theorem candidates_inside {I : Type} [Fintype I] {W : Word} {T : I → Word} {A : Finset ℕ}
    {r : ℕ} {X : Word} (hw : inside A W) (mem : X ∈ medCandidates W T A r) :
    inside A X := by
  exact @EditRadius.candidates_inside I _ W T A r X hw mem

theorem find_median {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i))
    (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    ∃ X ∈ medCandidates (T i₀) T A (2*d), inside A X ∧ minimumSum T X := by
  exact @EditRadius.find_median I _ T A i₀ d ha insideT diam

theorem budget_fits (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    enoughRows k V G ≤ (instanceRows k V G).card := by
  exact @EditRadius.budget_fits k V G hv

theorem hard_shape (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k) :
    Function.Injective (inputWords k V G) ∧ (∀ i, (inputWords k V G i).length = k+1) ∧
    (∀ i j, lev (inputWords k V G i) (inputWords k V G j) ≤ k+1) ∧
    ∃ i j, lev (inputWords k V G i) (inputWords k V G j) = k+1 := by
  exact @EditRadius.hard_shape k V G hk

theorem all_medians (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (X : Word) (opt : minimumSum (inputWords k V G) X) :
    X.length = k+1 ∧ (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∃ i, lev X (inputWords k V G i) = k+1 := by
  exact @EditRadius.all_medians k V G hv X opt

theorem clique_median (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  exact @EditRadius.clique_median k V G hv

theorem clique_constrained (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  exact @EditRadius.clique_constrained k V G hv

theorem clique_outliers (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) (hk : 2 ≤ k) :
    picked k V G ↔ ∃ X, (failed (inputWords k V G) (fun _ => k) X).card ≤ omissions k V G := by
  exact @EditRadius.clique_outliers k V G hv hk

theorem supersequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, (T i).length ≤ L) (hi : ∀ i, L - (T i).length ≤ r) :
    searches T (fun i => L - (T i).length) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ X.length ≤ L ∧ ∀ i, (T i).Sublist X := by
  exact @EditRadius.supersequence_search I _ T A i₀ L r ha ht lo hi

theorem subsequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, L ≤ (T i).length) (hi : ∀ i, (T i).length - L ≤ r) :
    searches T (fun i => (T i).length - L) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ L ≤ X.length ∧ ∀ i, X.Sublist (T i) := by
  exact @EditRadius.subsequence_search I _ T A i₀ L r ha ht lo hi

theorem disjoint_reps {I K : Type} [DecidableEq K] (F : Finset I) (L : I → Finset K)
    (b d : ℕ) (size : ∀ i ∈ F, (L i).card ≤ b) :
    ∃ S ⊆ F, S.card ≤ (1+b*d)^b ∧ ∀ Q : Finset K, Q.card ≤ d →
      (∃ i ∈ F, Disjoint (L i) Q) → ∃ j ∈ S, Disjoint (L j) Q := by
  exact @EditRadius.disjoint_reps I K _ F L b d size

theorem preserve_counts {I : Type} (T : I → Word) (b : I → ℕ) (r t : ℕ)
    (h : ∀ i, b i ≤ r) (F : Finset I) :
    ∃ S ⊆ F, S.card ≤ (t+1)*sampleBound r ∧ ∀ X,
      min (t+1) (violations T b X S).card = min (t+1) (violations T b X F).card := by
  exact @EditRadius.preserve_counts I T b r t h F

theorem binary_obstruction (r t : ℕ) :
    let I := (Fin (r+1) → Bool) × Fin (t+1)
    Fintype.card I = (t+1)*2^(r+1) ∧
    ∃ T : I → Word, (∀ i, inside {0,1} (T i) ∧ (T i).length = (r+1)*(4*r+1)) ∧
      (∀ X, t < (violations T (fun _ => r) X univ).card) ∧
      ∀ S : Finset I, S ⊂ univ → ∃ X, inside {0,1} X ∧ X.length = (r+1)*(4*r+1) ∧
        (violations T (fun _ => r) X S).card ≤ t := by
  exact @EditRadius.binary_obstruction r t

theorem insertion_obstruction (f : List Word) (m M L : ℕ)
    (bounds : ∀ w ∈ f, m ≤ w.length ∧ w.length ≤ M)
    (lo : ∃ w ∈ f, w.length = m) (hi : ∃ w ∈ f, w.length = M) (fit : M ≤ L)
    (no : ¬ ∃ X : Word, X.length ≤ L ∧ ∀ w ∈ f, w.Sublist X) :
    ∃ g : List Word, g.Sublist f ∧ (¬ ∃ X : Word, X.length ≤ L ∧ ∀ w ∈ g, w.Sublist X) ∧
      g.length ≤ 1 + ((List.range (L-M+1)).map fun i => (L-m+1)^i).sum := by
  exact @EditRadius.insertion_obstruction f m M L bounds lo hi fit no

end EditRadiusChallenge
