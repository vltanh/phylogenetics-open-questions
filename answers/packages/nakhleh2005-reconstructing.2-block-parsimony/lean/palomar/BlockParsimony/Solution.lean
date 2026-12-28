module

public import BlockParsimony

set_option autoImplicit false

@[expose] public section

namespace BlockParsimonyChallenge

open BlockParsimony
open Finset
open scoped BigOperators Classical

theorem word_transform {I A : Type} [Nonempty A]
    [Fintype I] (w : I → ℕ) (l : List I)
    (hl : l.Nodup) (ht : ∀ i, i ∈ l) :
    Transforms (A := I → A) (fun f => scan w f l) (BlockParsimony.distance w) := by
  exact BlockParsimony.word_transform w l hl ht

theorem vertex_elimination {V A : Type} [Nonempty A] {g : BlockParsimony.Net V} {m : LiftCost A} {d : A → A → ℕ} {v : V} {vs : List V}
    (hm : Transforms m d) (h : g.Ordered (v::vs))
    (q : BlockParsimony.Table V A) (s : BlockParsimony.Switch V) :
    mn (bill g d vs (push g m s v q) s) = mn (bill g d (v::vs) q s) := by
  exact BlockParsimony.vertex_elimination hm h q s

theorem switch_count {V : Type}
    (g : BlockParsimony.Net V) (p : BlockParsimony.Piece V) :
    Fintype.card (↥(p.bits g) → Bool) = 2 ^ (p.bits g).card := by
  exact BlockParsimony.switch_count g p

theorem piece_evaluation {V A : Type} [Nonempty A] {g : BlockParsimony.Net V} {m : LiftCost A} {d : A → A → ℕ} {p : BlockParsimony.Piece V} {vs : List V}
    (hm : Transforms m d) (hp : p.closed g)
    (h : g.Ordered (p.nodes ++ vs)) (q : BlockParsimony.Table V A) :
    optimum g d vs (collapse g m q p) = optimum g d (p.nodes ++ vs) q := by
  exact BlockParsimony.piece_evaluation hm hp h q

theorem word_program {V A : Type} [Nonempty A] {g : BlockParsimony.Net V}
    {I : Type} [Fintype I] {l : List (BlockParsimony.Piece V)}
    (h : g.Ordered (layout l)) (hc : BlockParsimony.Piece.legal g l)
    (w : I → ℕ) (order : List I) (ho : order.Nodup) (ht : ∀ i, i ∈ order)
    (q : BlockParsimony.Table V (I → A)) :
    words g l w order q = optimum g (BlockParsimony.distance w) (layout l) q := by
  exact BlockParsimony.word_program h hc w order ho ht q

theorem block_threshold {V A I : Type} [Nonempty A] [Fintype I] {g : BlockParsimony.Net V}
    {l : List (BlockParsimony.Piece V)} (h : g.Ordered (layout l)) (hc : BlockParsimony.Piece.legal g l)
    (w : I → ℕ) (order : List I) (ho : order.Nodup) (ht : ∀ i, i ∈ order)
    (K : ℕ) (L : V → (I → A) → Prop) :
    words g l w order (observe g K L) ≤ K ↔
    ∃ s X, respects (layout l) L X ∧ energy g (BlockParsimony.distance w) (layout l).toFinset s X ≤ K := by
  exact BlockParsimony.block_threshold h hc w order ho ht K L

theorem blob_schedule {V A B : Type} {g : BlockParsimony.Net V} {P : BlockParsimony.Partition V B} {vs : List V} {k : ℕ}
    [Fintype B] [Nonempty A] {I : Type} [Fintype I]
    (H : BlockParsimony.Split P g vs k) (w : I → ℕ) (order : List I)
    (ho : order.Nodup) (ht : ∀ i, i ∈ order) (q : BlockParsimony.Table V (I → A)) :
    ∃ l, Scheduled g vs k l ∧ words g l w order q = optimum g (BlockParsimony.distance w) vs q := by
  exact BlockParsimony.blob_schedule H w order ho ht q

theorem compressed_block {I J V A : Type} [Fintype I] [Nonempty A]
    [Fintype J] {g : BlockParsimony.Net V} {l : List (BlockParsimony.Piece V)}
    (h : g.Ordered (layout l)) (hc : BlockParsimony.Piece.legal g l) (π : J → I)
    (rename : J → A ≃ A) (q : I → BlockParsimony.Table V A) (order : List I)
    (ho : order.Nodup) (ht : ∀ i, i ∈ order) :
    words g l (frequency π) order (pack (frequency π) q) =
      mn (expanded g (layout l) π rename q) := by
  exact BlockParsimony.compressed_block h hc π rename q order ho ht

theorem independent_blocks {V B : Type}
    [Fintype B] (cost : B → BlockParsimony.Switch V → ℕ) :
    ∑ b, mn (cost b) = mn (fun t : B → BlockParsimony.Switch V => ∑ b, cost b (t b)) := by
  exact BlockParsimony.independent_blocks cost

theorem split_lower {V B I : Type} [Fintype I]
    [Fintype B] (π : I → B) (cost : I → BlockParsimony.Switch V → ℕ)
    (s : BlockParsimony.Switch V) :
    ∑ b, mn (fun t : BlockParsimony.Switch V => ∑ i with π i = b, cost i t) ≤ ∑ i, cost i s := by
  exact BlockParsimony.split_lower π cost s

theorem arbitrary_display {V A B : Type} [Fintype B] {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V} {k : ℕ}
    {I : Type} [Fintype I] (H : BlockParsimony.Split P g vs k)
    (s t : BlockParsimony.Switch V) (w : I → ℕ) (x : V → I → A) :
    energy g (BlockParsimony.distance w) vs.toFinset t x ≤ (k+1)*energy g (BlockParsimony.distance w) vs.toFinset s x := by
  exact BlockParsimony.arbitrary_display H s t w x

theorem merge_choices {V R A : Type} [Fintype R]
    (g : BlockParsimony.Net V) (S : Finset V) (d : R → A → A → ℕ)
    (X : R → V → A) (u : BlockParsimony.Switch V) :
    commonCost g S d (BlockParsimony.merge g d X) X ≤ commonCost g S d u X := by
  exact BlockParsimony.merge_choices g S d X u

theorem conflict_certificate {V R A : Type} [Fintype R] {g : BlockParsimony.Net V} {S : Finset V} {d : R → A → A → ℕ}
    {L : R → V → A → Prop} {s : R → BlockParsimony.Switch V} {X : R → V → A}
    (h : batchWitness g S d L s X) :
    commonCost g S d (BlockParsimony.merge g d X) X = privateCost g S d s X + discord g S d X := by
  exact BlockParsimony.conflict_certificate h

theorem conflict_gap {V R A : Type} [Fintype R] {g : BlockParsimony.Net V} {S : Finset V} {d : R → A → A → ℕ}
    {L : R → V → A → Prop} {s : R → BlockParsimony.Switch V} {X : R → V → A}
    (h : batchWitness g S d L s X) (t : BlockParsimony.Switch V)
    (Y : R → V → A) (hy : ∀ r, admissible S (L r) (Y r)) :
    privateCost g S d s X ≤ commonCost g S d t Y ∧
    commonCost g S d (BlockParsimony.merge g d X) X ≤ commonCost g S d t Y + discord g S d X := by
  exact BlockParsimony.conflict_gap h t Y hy

theorem branch_minimum {V A : Type}
    [Nonempty A] (g : BlockParsimony.Net V) (vs : List V) (d : A → A → ℕ)
    (q : BlockParsimony.Table V A) (v : V) :
    optimum g d vs q =
      min (optimum (force g v false) d vs q) (optimum (force g v true) d vs q) := by
  exact BlockParsimony.branch_minimum g vs d q v

theorem conflict_branch {V R A : Type} {g : BlockParsimony.Net V}
    [Fintype R] {d : R → A → A → ℕ} {X : R → V → A}
    {l : List (BlockParsimony.Piece V)} (h : g.Ordered (layout l)) (hc : BlockParsimony.Piece.legal g l)
    (hd : 0 < discord g (layout l).toFinset d X) :
    ∃ v ∈ layout l, (∀ b, (force g v b).Ordered (layout l) ∧ BlockParsimony.Piece.legal (force g v b) l ∧
      retics (force g v b) (layout l) + 1 = retics g (layout l)) ∧
      0 < tension g d X v := by
  exact BlockParsimony.conflict_branch h hc hd

theorem bypass_witness {V I A : Type} [Fintype I] {b : BlockParsimony.Passage V} {g : BlockParsimony.Net V} {vs : List V}
    (h : SingleExit b g vs) (w : I → ℕ) (s : BlockParsimony.Switch V)
    (x : V → I → A) :
    energy (bypass b g) (BlockParsimony.distance w) (b.keep vs) s x ≤ energy g (BlockParsimony.distance w) vs.toFinset s x ∧
    energy g (BlockParsimony.distance w) vs.toFinset s (stretch b g x) =
      energy (bypass b g) (BlockParsimony.distance w) (b.keep vs) s x := by
  exact BlockParsimony.bypass_witness h w s x

theorem bypass_optimum {V I A : Type} [Fintype I] {b : BlockParsimony.Passage V} {g : BlockParsimony.Net V} {vs : List V}
    [Nonempty A] (h : SingleExit b g vs)
    (w : I → ℕ) (fixed : V → Prop) (hf : ∀ v ∈ b.interior, ¬fixed v) (X : V → I → A) :
    BlockOpt g (BlockParsimony.distance w) vs.toFinset fixed X =
    BlockOpt (bypass b g) (BlockParsimony.distance w) (b.keep vs) fixed X := by
  exact BlockParsimony.bypass_optimum h w fixed hf X

theorem fixed_optimum {V I A : Type} [Fintype I] [Nonempty A]
    (g : BlockParsimony.Net V) (vs : List V) (w : I → ℕ) (fixed : V → Prop)
    (X : V → I → A) (K : ℕ) :
    BlockOpt g (BlockParsimony.distance w) vs.toFinset fixed X ≤ K ↔
      ∃ s Y, agrees fixed X Y ∧ energy g (BlockParsimony.distance w) vs.toFinset s Y ≤ K := by
  exact BlockParsimony.fixed_optimum g vs w fixed X K

theorem active_parts {V B A : Type} [Fintype B] {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V} {k : ℕ}
    {fixed : V → Prop} {x y : V → A}
    (H : BlockParsimony.Normal P g vs k fixed) (ha : agrees fixed x y)
    (s t : BlockParsimony.Switch V) :
    ∑ b, active P vs x y b ≤ 2 * (energy g mismatch vs.toFinset s x +
      energy g mismatch vs.toFinset t y) := by
  exact BlockParsimony.active_parts H ha s t

theorem disagreement {V B A : Type} [Fintype B] {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V}
    {k : ℕ} {fixed : V → Prop}
    {I : Type} [Fintype I] (H : BlockParsimony.Normal P g vs k fixed)
    (w : I → ℕ) (s t : BlockParsimony.Switch V) (X Y : V → I → A) (ha : agrees fixed X Y) :
    ∑ v ∈ vs.toFinset, BlockParsimony.distance w (X v) (Y v) ≤ widthLoss k *
      (energy g (BlockParsimony.distance w) vs.toFinset s X + energy g (BlockParsimony.distance w) vs.toFinset t Y) := by
  exact BlockParsimony.disagreement H w s t X Y ha

theorem mean_charge {V R C B A I : Type} [Fintype B] [Fintype R] [Fintype I]
    {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V} {k : ℕ} {fixed : V → Prop} {p : BlockParsimony.Plan V R C}
    (H : BlockParsimony.Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (w : I → ℕ) (s t : BlockParsimony.Switch V) (X Y : V → I → A) (ha : agrees fixed X Y) :
    (∑ r, energy g (BlockParsimony.distance w) vs.toFinset t (patch (p.pin r) X Y)) ≤
      Fintype.card R * energy g (BlockParsimony.distance w) vs.toFinset t Y +
      scale k * (energy g (BlockParsimony.distance w) vs.toFinset s X +
        energy g (BlockParsimony.distance w) vs.toFinset t Y) := by
  exact BlockParsimony.mean_charge H hs w s t X Y ha

theorem forest_minimum {V A : Type} [Nonempty A] {g : BlockParsimony.Net V} {vs : List V} {held : V → Prop}
    (ho : (insideNet g vs).Ordered vs)
    (h : exposed g vs held) (x : V → A) (s : BlockParsimony.Switch V) (K : ℕ) :
    forest g vs s held x ≤ K ↔
      ∃ y, agrees held x y ∧ energy g mismatch vs.toFinset s y ≤ K := by
  exact BlockParsimony.forest_minimum ho h x s K

theorem island_minimum {V A I : Type} [Nonempty A] [Fintype I] {g : BlockParsimony.Net V} {vs : List V} {held : V → Prop}
    (ho : (insideNet g vs).Ordered vs) (h : exposed g vs held)
    (w : I → ℕ) (X : V → I → A) :
    ∃ s Y, agrees held X Y ∧ energy g (BlockParsimony.distance w) vs.toFinset s Y = zoneBill g vs w held X := by
  exact BlockParsimony.island_minimum ho h w X

theorem simultaneous_repair {V R C A I : Type} [Nonempty A] [Fintype I] {g : BlockParsimony.Net V} {vs : List V} {p : BlockParsimony.Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (r : R) (X : V → I → A) :
    ∃ s Y, simultaneous g p vs fixed w X r s Y := by
  exact BlockParsimony.simultaneous_repair ho hs w fixed r X

theorem optimal_repair {V R C A I : Type} [Nonempty A] [Fintype I] {g : BlockParsimony.Net V} {vs : List V}
    {p : BlockParsimony.Plan V R C} {fixed : V → Prop}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) {X Y : V → I → A} {r : R} {s : BlockParsimony.Switch V}
    (h : simultaneous g p vs fixed w X r s Y)
    (c : C) (t : BlockParsimony.Switch V) (Z : V → I → A) (hz : pinned p fixed r X Z) :
    energy g (BlockParsimony.distance w) (group vs.toFinset (p.zone r) c) s Y ≤
    energy g (BlockParsimony.distance w) (group vs.toFinset (p.zone r) c) t Z := by
  exact BlockParsimony.optimal_repair ho hs w h c t Z hz

theorem finite_search {V R C A I : Type} [Nonempty A] [Fintype I] [Fintype C] {g : BlockParsimony.Net V} {vs : List V} {p : BlockParsimony.Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (s : BlockParsimony.Switch V) (X : V → I → A) :
    let b := improve g p vs fixed w s X
    agrees fixed X b.2 ∧ energy g (BlockParsimony.distance w) vs.toFinset b.1 b.2 ≤
      energy g (BlockParsimony.distance w) vs.toFinset s X ∧
    stable p g (BlockParsimony.distance w) vs.toFinset fixed b.1 b.2 := by
  exact BlockParsimony.finite_search ho hs w fixed s X

theorem approximation {V R C A B I : Type} [Nonempty A] [Fintype I] [Fintype C]
    {g : BlockParsimony.Net V} {vs : List V} {p : BlockParsimony.Plan V R C} {fixed : V → Prop}
    [Fintype R] [Fintype B] {P : BlockParsimony.Partition V B} {k : ℕ}
    (H : BlockParsimony.Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (he : p.sealed g vs.toFinset) (w : I → ℕ) (s : BlockParsimony.Switch V) (X : V → I → A)
    (a : ℕ) (hh : scale k * (2*a+1) ≤ Fintype.card R) :
    let b := improve g p vs fixed w s X
    agrees fixed X b.2 ∧ energy g (BlockParsimony.distance w) vs.toFinset b.1 b.2 ≤
      energy g (BlockParsimony.distance w) vs.toFinset s X ∧
    a * energy g (BlockParsimony.distance w) vs.toFinset b.1 b.2 ≤
      (a+1) * BlockOpt g (BlockParsimony.distance w) vs.toFinset fixed X := by
  exact BlockParsimony.approximation H hs he w s X a hh

theorem survey_exists {V B : Type} {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V} {k : ℕ}
    (H : BlockParsimony.Split P g vs k) : Nonempty (Survey P g vs) := by
  exact BlockParsimony.survey_exists H

theorem depth_slice {V B : Type} [Fintype B] {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V} {k : ℕ} {fixed : V → Prop}
    (H : BlockParsimony.Binary P g vs k fixed) (q : Survey P g vs)
    (b : B) (n : ℕ) :
    (slice (body P vs b) q.depth n).card ≤ 2 * (k+1) := by
  exact BlockParsimony.depth_slice H q b n

theorem strip_cover {V B : Type} [Fintype B] {P : BlockParsimony.Partition V B} {g : BlockParsimony.Net V} {vs : List V} {k : ℕ} {fixed : V → Prop}
    (H : BlockParsimony.Binary P g vs k fixed) (h : ℕ) :
    ∃ p : BlockParsimony.Plan V (Fin h) (B × Finset V), p.sparse vs.toFinset ∧
      Fit p g vs.toFinset k h := by
  exact BlockParsimony.strip_cover H h

theorem block_scheme {V I A B : Type} [Nonempty A] [Fintype I] {g : BlockParsimony.Net V} {P : BlockParsimony.Partition V B}
    {vs : List V} {k : ℕ} {fixed : V → Prop}
    [Fintype B] [Fintype V] (H : BlockParsimony.Binary P g vs k fixed) (a : ℕ) :
    let h := scale k * (2*a+1)
    ∃ p : BlockParsimony.Plan V (Fin h) (B × Finset V), p.sparse vs.toFinset ∧ Fit p g vs.toFinset k h ∧
    ∀ (w : I → ℕ) (s : BlockParsimony.Switch V) (X : V → I → A),
      let b := improve g p vs fixed w s X
      agrees fixed X b.2 ∧ energy g (BlockParsimony.distance w) vs.toFinset b.1 b.2 ≤
        energy g (BlockParsimony.distance w) vs.toFinset s X ∧
      a * energy g (BlockParsimony.distance w) vs.toFinset b.1 b.2 ≤
        (a+1) * BlockOpt g (BlockParsimony.distance w) vs.toFinset fixed X := by
  exact BlockParsimony.block_scheme H a

theorem best_shift {V A I C R : Type} [Nonempty A] [Fintype I] [Fintype C]
    [Nonempty R] {g : BlockParsimony.Net V} {vs : List V} {p : BlockParsimony.Plan V R C}
    (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (X : V → I → A) :
    ∃ s Y, (∃ r, simultaneous g p vs fixed w X r s Y) ∧
      ∀ r t Z, pinned p fixed r X Z →
        energy g (BlockParsimony.distance w) vs.toFinset s Y ≤ energy g (BlockParsimony.distance w) vs.toFinset t Z := by
  exact BlockParsimony.best_shift ho hs w fixed X

theorem weighted_rounds {V A I C R B : Type} [Nonempty A] [Fintype I]
    [Fintype R] [Fintype B] {g : BlockParsimony.Net V} {vs : List V} {p : BlockParsimony.Plan V R C}
    {fixed : V → Prop} {P : BlockParsimony.Partition V B} {k : ℕ}
    (H : BlockParsimony.Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (a i : ℕ) (hh : Fintype.card R = scale k * (2*a+1)) (w : I → ℕ)
    (s : ℕ → BlockParsimony.Switch V) (X : ℕ → V → I → A)
    (stay : ∀ j < i, agrees fixed (X j) (X (j+1)))
    (best : ∀ j < i, ∀ r t Z, pinned p fixed r (X j) Z →
      energy g (BlockParsimony.distance w) vs.toFinset (s (j+1)) (X (j+1)) ≤
        energy g (BlockParsimony.distance w) vs.toFinset t Z)
    (stop : a * energy g (BlockParsimony.distance w) vs.toFinset (s 0) (X 0) < (2*a+1)^i) :
    agrees fixed (X 0) (X i) ∧
      a * energy g (BlockParsimony.distance w) vs.toFinset (s i) (X i) ≤
        (a+1) * BlockOpt g (BlockParsimony.distance w) vs.toFinset fixed (X 0) := by
  exact BlockParsimony.weighted_rounds H hs a i hh w s X stay best stop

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
  exact BlockParsimony.transfer_savings gain rival total before pay used pair budget arity matching choice mono greedy account

theorem budget_loss {V I A : Type} [Fintype I] (g : BlockParsimony.Net V)
    (vs : List V) (w : I → ℕ) (s t : BlockParsimony.Switch V) (X : V → I → A) :
    energy g (BlockParsimony.distance w) vs.toFinset t X ≤ energy g (BlockParsimony.distance w) vs.toFinset s X +
      retics g vs * ∑ i, w i := by
  exact BlockParsimony.budget_loss g vs w s t X

end BlockParsimonyChallenge
