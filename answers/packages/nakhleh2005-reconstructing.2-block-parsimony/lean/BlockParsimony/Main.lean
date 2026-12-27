module

public import BlockParsimony.Rounds
public import BlockParsimony.Gain

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- `lem:fibres` -/
theorem word_transform {I A : Type} [Nonempty A]
    [Fintype I] (w : I → ℕ) (l : List I)
    (hl : l.Nodup) (ht : ∀ i, i ∈ l) :
    Transforms (A := I → A) (fun f => scan w f l) (distance w) := by
  exact scan_correct w l hl ht

/-- `lem:step` -/
theorem vertex_elimination {V A : Type} [Nonempty A] {g : Net V} {m : LiftCost A} {d : A → A → ℕ} {v : V} {vs : List V}
    (hm : Transforms m d) (h : g.Ordered (v::vs))
    (q : Table V A) (s : Switch V) :
    mn (bill g d vs (push g m s v q) s) = mn (bill g d (v::vs) q s) := by
  exact push_exact hm h q s

/-- `lem:piece` -/
theorem switch_count {V : Type}
    (g : Net V) (p : Piece V) :
    Fintype.card (↥(p.bits g) → Bool) = 2 ^ (p.bits g).card := by
  exact piece_choices g p

/-- `lem:piece` -/
theorem piece_evaluation {V A : Type} [Nonempty A] {g : Net V} {m : LiftCost A} {d : A → A → ℕ} {p : Piece V} {vs : List V}
    (hm : Transforms m d) (hp : p.closed g)
    (h : g.Ordered (p.nodes ++ vs)) (q : Table V A) :
    optimum g d vs (collapse g m q p) = optimum g d (p.nodes ++ vs) q := by
  exact collapse_exact hm hp h q

/-- `thm:block` -/
theorem word_program {V A : Type} [Nonempty A] {g : Net V}
    {I : Type} [Fintype I] {l : List (Piece V)}
    (h : g.Ordered (layout l)) (hc : Piece.legal g l)
    (w : I → ℕ) (order : List I) (ho : order.Nodup) (ht : ∀ i, i ∈ order)
    (q : Table V (I → A)) :
    words g l w order q = optimum g (distance w) (layout l) q := by
  exact words_exact h hc w order ho ht q

/-- `thm:block` -/
theorem block_threshold {V A I : Type} [Nonempty A] [Fintype I] {g : Net V}
    {l : List (Piece V)} (h : g.Ordered (layout l)) (hc : Piece.legal g l)
    (w : I → ℕ) (order : List I) (ho : order.Nodup) (ht : ∀ i, i ∈ order)
    (K : ℕ) (L : V → (I → A) → Prop) :
    words g l w order (observe g K L) ≤ K ↔
    ∃ s X, respects (layout l) L X ∧ energy g (distance w) (layout l).toFinset s X ≤ K := by
  exact decision h hc w order ho ht K L

/-- `thm:layout` -/
theorem blob_schedule {V A B : Type} {g : Net V} {P : Partition V B} {vs : List V} {k : ℕ}
    [Fintype B] [Nonempty A] {I : Type} [Fintype I]
    (H : Split P g vs k) (w : I → ℕ) (order : List I)
    (ho : order.Nodup) (ht : ∀ i, i ∈ order) (q : Table V (I → A)) :
    ∃ l, Scheduled g vs k l ∧ words g l w order q = optimum g (distance w) vs q := by
  exact Split.scheduled H w order ho ht q

/-- `thm:merge` -/
theorem compressed_block {I J V A : Type} [Fintype I] [Nonempty A]
    [Fintype J] {g : Net V} {l : List (Piece V)}
    (h : g.Ordered (layout l)) (hc : Piece.legal g l) (π : J → I)
    (rename : J → A ≃ A) (q : I → Table V A) (order : List I)
    (ho : order.Nodup) (ht : ∀ i, i ∈ order) :
    words g l (frequency π) order (pack (frequency π) q) =
      mn (expanded g (layout l) π rename q) := by
  exact solve_expanded h hc π rename q order ho ht

/-- `lem:independent` -/
theorem independent_blocks {V B : Type}
    [Fintype B] (cost : B → Switch V → ℕ) :
    ∑ b, mn (cost b) = mn (fun t : B → Switch V => ∑ b, cost b (t b)) := by
  exact block_optima cost

/-- `lem:independent` -/
theorem split_lower {V B I : Type} [Fintype I]
    [Fintype B] (π : I → B) (cost : I → Switch V → ℕ)
    (s : Switch V) :
    ∑ b, mn (fun t : Switch V => ∑ i with π i = b, cost i t) ≤ ∑ i, cost i s := by
  exact block_lower π cost s

/-- `lem:ratio` -/
theorem arbitrary_display {V A B : Type} [Fintype B] {P : Partition V B} {g : Net V} {vs : List V} {k : ℕ}
    {I : Type} [Fintype I] (H : Split P g vs k)
    (s t : Switch V) (w : I → ℕ) (x : V → I → A) :
    energy g (distance w) vs.toFinset t x ≤ (k+1)*energy g (distance w) vs.toFinset s x := by
  exact Split.word_ratio H s t w x

/-- `lem:vote` -/
theorem merge_choices {V R A : Type} [Fintype R]
    (g : Net V) (S : Finset V) (d : R → A → A → ℕ)
    (X : R → V → A) (u : Switch V) :
    commonCost g S d (merge g d X) X ≤ commonCost g S d u X := by
  exact cheaper g S d X u

/-- `thm:regret` -/
theorem conflict_certificate {V R A : Type} [Fintype R] {g : Net V} {S : Finset V} {d : R → A → A → ℕ}
    {L : R → V → A → Prop} {s : R → Switch V} {X : R → V → A}
    (h : batchWitness g S d L s X) :
    commonCost g S d (merge g d X) X = privateCost g S d s X + discord g S d X := by
  exact conflict_value h

/-- `thm:regret` -/
theorem conflict_gap {V R A : Type} [Fintype R] {g : Net V} {S : Finset V} {d : R → A → A → ℕ}
    {L : R → V → A → Prop} {s : R → Switch V} {X : R → V → A}
    (h : batchWitness g S d L s X) (t : Switch V)
    (Y : R → V → A) (hy : ∀ r, admissible S (L r) (Y r)) :
    privateCost g S d s X ≤ commonCost g S d t Y ∧
    commonCost g S d (merge g d X) X ≤ commonCost g S d t Y + discord g S d X := by
  exact conflict_upper h t Y hy

/-- `lem:branch` -/
theorem branch_minimum {V A : Type}
    [Nonempty A] (g : Net V) (vs : List V) (d : A → A → ℕ)
    (q : Table V A) (v : V) :
    optimum g d vs q =
      min (optimum (force g v false) d vs q) (optimum (force g v true) d vs q) := by
  exact force_min g vs d q v

/-- `lem:branch` -/
theorem conflict_branch {V R A : Type} {g : Net V}
    [Fintype R] {d : R → A → A → ℕ} {X : R → V → A}
    {l : List (Piece V)} (h : g.Ordered (layout l)) (hc : Piece.legal g l)
    (hd : 0 < discord g (layout l).toFinset d X) :
    ∃ v ∈ layout l, (∀ b, (force g v b).Ordered (layout l) ∧ Piece.legal (force g v b) l ∧
      retics (force g v b) (layout l) + 1 = retics g (layout l)) ∧
      0 < tension g d X v := by
  exact choose_branch h hc hd

/-- `lem:bypass` -/
theorem bypass_witness {V I A : Type} [Fintype I] {b : Passage V} {g : Net V} {vs : List V}
    (h : SingleExit b g vs) (w : I → ℕ) (s : Switch V)
    (x : V → I → A) :
    energy (bypass b g) (distance w) (b.keep vs) s x ≤ energy g (distance w) vs.toFinset s x ∧
    energy g (distance w) vs.toFinset s (stretch b g x) =
      energy (bypass b g) (distance w) (b.keep vs) s x := by
  exact SingleExit.words h w s x

/-- `lem:bypass` -/
theorem bypass_optimum {V I A : Type} [Fintype I] {b : Passage V} {g : Net V} {vs : List V}
    [Nonempty A] (h : SingleExit b g vs)
    (w : I → ℕ) (fixed : V → Prop) (hf : ∀ v ∈ b.interior, ¬fixed v) (X : V → I → A) :
    BlockOpt g (distance w) vs.toFinset fixed X =
    BlockOpt (bypass b g) (distance w) (b.keep vs) fixed X := by
  exact SingleExit.suppress h w fixed hf X

/-- `lem:bypass` -/
theorem fixed_optimum {V I A : Type} [Fintype I] [Nonempty A]
    (g : Net V) (vs : List V) (w : I → ℕ) (fixed : V → Prop)
    (X : V → I → A) (K : ℕ) :
    BlockOpt g (distance w) vs.toFinset fixed X ≤ K ↔
      ∃ s Y, agrees fixed X Y ∧ energy g (distance w) vs.toFinset s Y ≤ K := by
  exact opt_decides g vs w fixed X K

/-- `lem:touched` -/
theorem active_parts {V B A : Type} [Fintype B] {P : Partition V B} {g : Net V} {vs : List V} {k : ℕ}
    {fixed : V → Prop} {x y : V → A}
    (H : Normal P g vs k fixed) (ha : agrees fixed x y)
    (s t : Switch V) :
    ∑ b, active P vs x y b ≤ 2 * (energy g mismatch vs.toFinset s x +
      energy g mismatch vs.toFinset t y) := by
  exact Normal.touched H ha s t

/-- `lem:loss` -/
theorem disagreement {V B A : Type} [Fintype B] {P : Partition V B} {g : Net V} {vs : List V}
    {k : ℕ} {fixed : V → Prop}
    {I : Type} [Fintype I] (H : Normal P g vs k fixed)
    (w : I → ℕ) (s t : Switch V) (X Y : V → I → A) (ha : agrees fixed X Y) :
    ∑ v ∈ vs.toFinset, distance w (X v) (Y v) ≤ widthLoss k *
      (energy g (distance w) vs.toFinset s X + energy g (distance w) vs.toFinset t Y) := by
  exact Normal.word H w s t X Y ha

/-- `lem:average` -/
theorem mean_charge {V R C B A I : Type} [Fintype B] [Fintype R] [Fintype I]
    {P : Partition V B} {g : Net V} {vs : List V} {k : ℕ} {fixed : V → Prop} {p : Plan V R C}
    (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (w : I → ℕ) (s t : Switch V) (X Y : V → I → A) (ha : agrees fixed X Y) :
    (∑ r, energy g (distance w) vs.toFinset t (patch (p.pin r) X Y)) ≤
      Fintype.card R * energy g (distance w) vs.toFinset t Y +
      scale k * (energy g (distance w) vs.toFinset s X +
        energy g (distance w) vs.toFinset t Y) := by
  exact Normal.mean H hs w s t X Y ha

/-- `lem:forest` -/
theorem forest_minimum {V A : Type} [Nonempty A] {g : Net V} {vs : List V} {held : V → Prop}
    (ho : (insideNet g vs).Ordered vs)
    (h : exposed g vs held) (x : V → A) (s : Switch V) (K : ℕ) :
    forest g vs s held x ≤ K ↔
      ∃ y, agrees held x y ∧ energy g mismatch vs.toFinset s y ≤ K := by
  exact forest_exact ho h x s K

/-- `lem:island` -/
theorem island_minimum {V A I : Type} [Nonempty A] [Fintype I] {g : Net V} {vs : List V} {held : V → Prop}
    (ho : (insideNet g vs).Ordered vs) (h : exposed g vs held)
    (w : I → ℕ) (X : V → I → A) :
    ∃ s Y, agrees held X Y ∧ energy g (distance w) vs.toFinset s Y = zoneBill g vs w held X := by
  exact zone_attain ho h w X

/-- `lem:assemble` -/
theorem simultaneous_repair {V R C A I : Type} [Nonempty A] [Fintype I] {g : Net V} {vs : List V} {p : Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (r : R) (X : V → I → A) :
    ∃ s Y, simultaneous g p vs fixed w X r s Y := by
  exact solve_shift ho hs w fixed r X

/-- `lem:assemble` -/
theorem optimal_repair {V R C A I : Type} [Nonempty A] [Fintype I] {g : Net V} {vs : List V}
    {p : Plan V R C} {fixed : V → Prop}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) {X Y : V → I → A} {r : R} {s : Switch V}
    (h : simultaneous g p vs fixed w X r s Y)
    (c : C) (t : Switch V) (Z : V → I → A) (hz : pinned p fixed r X Z) :
    energy g (distance w) (group vs.toFinset (p.zone r) c) s Y ≤
    energy g (distance w) (group vs.toFinset (p.zone r) c) t Z := by
  exact exact_shift ho hs w h c t Z hz

/-- `lem:terminal` -/
theorem finite_search {V R C A I : Type} [Nonempty A] [Fintype I] [Fintype C] {g : Net V} {vs : List V} {p : Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (s : Switch V) (X : V → I → A) :
    let b := improve g p vs fixed w s X
    agrees fixed X b.2 ∧ energy g (distance w) vs.toFinset b.1 b.2 ≤
      energy g (distance w) vs.toFinset s X ∧
    stable p g (distance w) vs.toFinset fixed b.1 b.2 := by
  exact improves ho hs w fixed s X

/-- `thm:stable` -/
theorem approximation {V R C A B I : Type} [Nonempty A] [Fintype I] [Fintype C]
    {g : Net V} {vs : List V} {p : Plan V R C} {fixed : V → Prop}
    [Fintype R] [Fintype B] {P : Partition V B} {k : ℕ}
    (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (he : p.sealed g vs.toFinset) (w : I → ℕ) (s : Switch V) (X : V → I → A)
    (a : ℕ) (hh : scale k * (2*a+1) ≤ Fintype.card R) :
    let b := improve g p vs fixed w s X
    agrees fixed X b.2 ∧ energy g (distance w) vs.toFinset b.1 b.2 ≤
      energy g (distance w) vs.toFinset s X ∧
    a * energy g (distance w) vs.toFinset b.1 b.2 ≤
      (a+1) * BlockOpt g (distance w) vs.toFinset fixed X := by
  exact approximate H hs he w s X a hh

/-- `lem:survey` -/
theorem survey_exists {V B : Type} {P : Partition V B} {g : Net V} {vs : List V} {k : ℕ}
    (H : Split P g vs k) : Nonempty (Survey P g vs) := by
  exact Split.survey H

/-- `lem:slices` -/
theorem depth_slice {V B : Type} [Fintype B] {P : Partition V B} {g : Net V} {vs : List V} {k : ℕ} {fixed : V → Prop}
    (H : Binary P g vs k fixed) (q : Survey P g vs)
    (b : B) (n : ℕ) :
    (slice (body P vs b) q.depth n).card ≤ 2 * (k+1) := by
  exact Binary.slices H q b n

/-- `thm:cover` -/
theorem strip_cover {V B : Type} [Fintype B] {P : Partition V B} {g : Net V} {vs : List V} {k : ℕ} {fixed : V → Prop}
    (H : Binary P g vs k fixed) (h : ℕ) :
    ∃ p : Plan V (Fin h) (B × Finset V), p.sparse vs.toFinset ∧
      Fit p g vs.toFinset k h := by
  exact Binary.partition H h

/-- `thm:scheme` -/
theorem block_scheme {V I A B : Type} [Nonempty A] [Fintype I] {g : Net V} {P : Partition V B}
    {vs : List V} {k : ℕ} {fixed : V → Prop}
    [Fintype B] [Fintype V] (H : Binary P g vs k fixed) (a : ℕ) :
    let h := scale k * (2*a+1)
    ∃ p : Plan V (Fin h) (B × Finset V), p.sparse vs.toFinset ∧ Fit p g vs.toFinset k h ∧
    ∀ (w : I → ℕ) (s : Switch V) (X : V → I → A),
      let b := improve g p vs fixed w s X
      agrees fixed X b.2 ∧ energy g (distance w) vs.toFinset b.1 b.2 ≤
        energy g (distance w) vs.toFinset s X ∧
      a * energy g (distance w) vs.toFinset b.1 b.2 ≤
        (a+1) * BlockOpt g (distance w) vs.toFinset fixed X := by
  exact scheme H a

/-- `thm:rounds` -/
theorem best_shift {V A I C R : Type} [Nonempty A] [Fintype I] [Fintype C]
    [Nonempty R] {g : Net V} {vs : List V} {p : Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (X : V → I → A) :
    ∃ s Y, (∃ r, simultaneous g p vs fixed w X r s Y) ∧
      ∀ r t Z, pinned p fixed r X Z →
        energy g (distance w) vs.toFinset s Y ≤ energy g (distance w) vs.toFinset t Z := by
  exact cheapest ho hs w fixed X

/-- `thm:rounds` -/
theorem weighted_rounds {V A I C R B : Type} [Nonempty A] [Fintype I]
    [Fintype R] [Fintype B] {g : Net V} {vs : List V} {p : Plan V R C}
    {fixed : V → Prop} {P : Partition V B} {k : ℕ}
    (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (a i : ℕ) (hh : Fintype.card R = scale k * (2*a+1)) (w : I → ℕ)
    (s : ℕ → Switch V) (X : ℕ → V → I → A)
    (stay : ∀ j < i, agrees fixed (X j) (X (j+1)))
    (best : ∀ j < i, ∀ r t Z, pinned p fixed r (X j) Z →
      energy g (distance w) vs.toFinset (s (j+1)) (X (j+1)) ≤
        energy g (distance w) vs.toFinset t Z)
    (stop : a * energy g (distance w) vs.toFinset (s 0) (X 0) < (2*a+1)^i) :
    agrees fixed (X 0) (X i) ∧
      a * energy g (distance w) vs.toFinset (s i) (X i) ≤
        (a+1) * BlockOpt g (distance w) vs.toFinset fixed (X 0) := by
  exact capped_run H hs a i hh w s X stay best stop

/-- `thm:menu` -/
theorem transfer_savings {I J R E : Type} [Fintype I] [Fintype J] [Fintype R]
    [LinearOrder R] (gain : J → I → ℕ) (rival total : I → ℕ)
    (before : R → I → ℕ) (pay : R → ℕ) (used : R → Finset E) (pair : J → Finset E)
    (budget : Fintype.card J ≤ Fintype.card R)
    (arity : ∀ r, (used r).card ≤ 2)
    (matching : ∀ i j e, e ∈ pair i → e ∈ pair j → i = j)
    (choice : ∀ i, rival i = 0 ∨ ∃ j, rival i = gain j i)
    (mono : ∀ r i, before r i ≤ total i)
    (greedy : ∀ r j, (∀ u < r, Disjoint (used u) (pair j)) →
      (∑ i, (gain j i - before r i)) ≤ pay r)
    (account : ∑ r, pay r = ∑ i, total i) :
    (∑ i, rival i) ≤ 3 * ∑ i, total i := by
  exact matching_bound gain rival total before pay used pair budget arity matching choice mono greedy account

/-- `lem:budget` -/
theorem budget_loss {V I A : Type} [Fintype I] (g : Net V)
    (vs : List V) (w : I → ℕ) (s t : Switch V) (X : V → I → A) :
    energy g (distance w) vs.toFinset t X ≤ energy g (distance w) vs.toFinset s X +
      retics g vs * ∑ i, w i := by
  exact switch_loss g vs w s t X

end
end BlockParsimony
