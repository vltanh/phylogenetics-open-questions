module

public import StrictTransfer.BagDefs
public import StrictTransfer.CladeDefs
public import StrictTransfer.Defs
public import StrictTransfer.ExampleDefs
public import StrictTransfer.MarkDefs
public import StrictTransfer.RankDefs
public import StrictTransfer.RouteDefs
public import StrictTransfer.SearchDefs

@[expose] public section

namespace StrictTransfer
open Finset

theorem calendar_order {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) {gap : V → ℕ}
    (h : Calendar w gap) : Ordered w := by
  sorry

theorem gap_spec {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V] (x : V) (n : ℕ) :
    firstGap w x ≤ n ↔ ∀ i y, Touch w i y → y < x → i.val < n := by
  sorry

theorem earliest {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V]
    (h : Ordered w) : Calendar w (firstGap w) := by
  sorry

theorem gap_minimum {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V] {gap : V → ℕ}
    (h : Calendar w gap) : firstGap w ≤ gap := by
  sorry

theorem chronology {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k)
    [DecidableLT V] : Ordered w ↔ ∃ gap, Calendar w gap := by
  sorry

theorem from_times {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) {birth : V → ℕ} {date : Fin k → ℕ}
    (h : Timed w birth date) :
    Ordered w := by
  sorry

theorem to_times {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) {gap : V → ℕ} (h : Calendar w gap)
    {H : ℕ} (hh : 0 < H) (rank : V → ℕ)
    (hr : StrictMono rank) (hb : ∀ x, 0 < rank x ∧ rank x < H) :
    Timed w (liftGap H rank gap) (tick H) := by
  sorry

theorem lift_injective {V : Type*} {H : ℕ} (rank gap : V → ℕ) (hr : Function.Injective rank)
    (hb : ∀ x, rank x < H) : Function.Injective (liftGap H rank gap) := by
  sorry

theorem timed_iff {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V] {H : ℕ} (hh : 0 < H)
    (rank : V → ℕ) (hr : StrictMono rank)
    (hb : ∀ x, 0 < rank x ∧ rank x < H) :
    Ordered w ↔ ∃ birth date, Timed w birth date := by
  sorry

theorem merged {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (i : Fin k) (a : V) :
    jump w i a ≤ (w i).2 ↔ a ≤ (w i).1 ∨ a ≤ (w i).2 := by
  sorry

theorem stable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (ht : TreeOrder V)
    {g h : V → ℕ}
    (hg : Calendar w g) (hh : Calendar w h) {x : V} {i : Fin k}
    (lo : g x ≤ i.val) (hi : i.val < h x) (a : V) : jump w i a ≤ x ↔ a ≤ x := by
  sorry

theorem along {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (ht : TreeOrder V)
    {g h : V → ℕ} (hg : Calendar w g) (hh : Calendar w h)
    (x a : V) (m : ℕ) (lo : g x ≤ m) (hi : m ≤ h x) :
    location w a m ≤ x ↔ location w a (g x) ≤ x := by
  sorry

theorem invariant {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    [Fintype L] (leaf : L → V) (ht : TreeOrder V) {g h : V → ℕ}
    (hg : Calendar w g) (hh : Calendar w h) :
    atVertex w leaf g = atVertex w leaf h := by
  sorry

theorem recognize_iff {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    [Fintype L] (leaf : L → V) [Fintype V] [DecidableEq L] [DecidableLT V] (ht : TreeOrder V) (root : V)
    (goal : Finset (Finset L)) :
    Recognizes w leaf root goal ↔ Displays w leaf root goal := by
  sorry

theorem hit_spec {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V] [Fintype L]
    [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V) (k : ℕ) :
    hit leaf root goal k = true ↔ feasible leaf root goal k := by
  sorry

theorem candidates_spec {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V]
    [Fintype L] [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V)
    (b k : ℕ) :
    k ∈ candidates leaf root goal b ↔
      k = b+1 ∨ (k ≤ b ∧ feasible leaf root goal k) := by
  sorry

theorem budget {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V] [Fintype L]
    [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V) (b m : ℕ)
    (hm : m ≤ b) :
    best leaf root goal b ≤ m ↔ ∃ k ≤ m, feasible leaf root goal k := by
  sorry

theorem best_result {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V] [Fintype L]
    [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V) (b : ℕ) :
    let m := best leaf root goal b
    (m = b+1 ∧ ∀ k ≤ b, ¬ feasible leaf root goal k) ∨
    (m ≤ b ∧ feasible leaf root goal m ∧ ∀ k, feasible leaf root goal k → m ≤ k) := by
  sorry

theorem stationary {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    (leaf : L → V) (ht : TreeOrder V) {gap : V → ℕ} (hg : Calendar w gap)
    (x : V) (s : Finset L) (ha : ∀ i, ¬ onRoute leaf x s (w i).1)
    (t : L) (hmem : t ∈ s) (hx : leaf t ≤ x) (n : ℕ) (hn : n ≤ gap x) :
    location w (leaf t) n = leaf t := by
  sorry

theorem unchanged {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    (leaf : L → V) [Fintype L] (ht : TreeOrder V) {gap : V → ℕ} (hg : Calendar w gap)
    (x : V) (s : Finset L) (ha : ∀ i, ¬ onRoute leaf x s (w i).1)
    (y : V) (hxy : y ≤ x) (t : L) (hs : t ∈ s) (hx : leaf t ≤ x) :
    t ∈ atVertex w leaf gap y ↔ leaf t ≤ y := by
  sorry

theorem obstruction {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    (leaf : L → V) [Fintype V] [Fintype L] [DecidableEq L] (ht : TreeOrder V) (root : V)
    (goal : Finset (Finset L))
    (he : Displays w leaf root goal) (x y : V) (hy : y ≤ x) (a b c : L)
    (ha : leaf a ≤ y) (hb : leaf b ≤ y) (hc : leaf c ≤ x) (hcy : ¬ leaf c ≤ y)
    (miss : ∀ C ∈ goal, a ∈ C → b ∈ C → c ∈ C) :
    ∃ i, onRoute leaf x {a,b,c} (w i).1 := by
  sorry

theorem packing {V : Type*} {k : ℕ} (w : Word V k) {I : Type*} [Fintype I] (path : I → V → Prop)
    (hd : ∀ i j x, path i x → path j x → i = j)
    (hh : ∀ p, ∃ i : Fin k, path p (w i).1) : Fintype.card I ≤ k := by
  sorry

theorem sample_order : TreeOrder Sample := by
  sorry

theorem extended_order : TreeOrder Full := by
  sorry

theorem reject_one : ∀ r d, tryOne r d = false := by
  sorry

theorem sampled_witness : Recognizes twice tip top geneTree := by
  sorry

theorem ghost_witness : Recognizes once embedTip fullTop geneTree := by
  sorry

theorem sampled_zero :
    family (fun i : Fin 0 => Fin.elim0 i : Word Sample 0) tip (fun _ => 0) ≠ geneTree := by
  sorry

theorem ghost_zero :
    family (fun i : Fin 0 => Fin.elim0 i : Word Full 0) embedTip (fun _ => 0) ≠ geneTree := by
  sorry

theorem no_single : ¬feasible tip top geneTree 1 := by
  sorry

theorem sampled_minimum : best tip top geneTree 2 = 2 := by
  sorry

theorem extended_minimum : best embedTip fullTop geneTree 1 = 1 := by
  sorry

theorem origin {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (v : V) (n : ℕ) :
    location w v n = v ∨ ∃ i : Fin k, i.val < n ∧ location w v n = (w i).2 := by
  sorry

theorem witnesses {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    [Fintype L] (leaf : L → V) [DecidableEq V] (hu : Useful w leaf) (pick : Fin k → V)
    (hp : ∀ i, pick i ≤ (w i).2) :
    ∀ i x, Touch w i x → Marked (anchors leaf pick) x := by
  sorry

theorem ghost_budget {V L : Type*} [Fintype L] (leaf : L → V) [DecidableEq V] {k : ℕ} (pick : Fin k → V) :
    (anchors leaf pick \ univ.image leaf).card ≤ k := by
  sorry

theorem double_mem {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V) (i : I) (x : V)
    (b : Bool) :
    (x,b) ∈ doubleBags B donors i ↔ x ∈ B i ∨ b = true ∧ x ∈ donors := by
  sorry

theorem double_capacity {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V) (i : I) :
    (doubleBags B donors i).card ≤ (B i).card + (B i).card + donors.card := by
  sorry

theorem double_traces {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)
    {between : I → I → I → Prop} (h : traces between B) :
    traces between (doubleBags B donors) := by
  sorry

theorem vertical {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V) (x y : V)
    (h : together B x y) (b : Bool) :
    together (doubleBags B donors) (x,b) (y,b) := by
  sorry

theorem matching {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)
    {between : I → I → I → Prop} (h : traces between B) (x : V) :
    together (doubleBags B donors) (x,false) (x,true) := by
  sorry

theorem horizontal {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)
    {between : I → I → I → Prop} (h : traces between B) (x y : V)
    (hy : y ∈ donors) : together (doubleBags B donors) (x,true) (y,true) := by
  sorry

end StrictTransfer
