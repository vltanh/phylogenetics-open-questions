module

public import StrictTransfer

@[expose] public section

namespace StrictTransfer
open Finset

theorem calendar_order {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) {gap : V → ℕ}
    (h : Calendar w gap) : Ordered w := by
  exact StrictTransfer.Proof.calendar_order w h

theorem gap_spec {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V] (x : V) (n : ℕ) :
    firstGap w x ≤ n ↔ ∀ i y, Touch w i y → y < x → i.val < n := by
  exact StrictTransfer.Proof.gap_spec w x n

theorem earliest {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V]
    (h : Ordered w) : Calendar w (firstGap w) := by
  exact StrictTransfer.Proof.earliest w h

theorem gap_minimum {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V] {gap : V → ℕ}
    (h : Calendar w gap) : firstGap w ≤ gap := by
  exact StrictTransfer.Proof.gap_minimum w h

theorem chronology {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k)
    [DecidableLT V] : Ordered w ↔ ∃ gap, Calendar w gap := by
  exact StrictTransfer.Proof.chronology w

theorem from_times {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) {birth : V → ℕ} {date : Fin k → ℕ}
    (h : Timed w birth date) :
    Ordered w := by
  exact StrictTransfer.Proof.from_times w h

theorem to_times {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) {gap : V → ℕ} (h : Calendar w gap)
    {H : ℕ} (hh : 0 < H) (rank : V → ℕ)
    (hr : StrictMono rank) (hb : ∀ x, 0 < rank x ∧ rank x < H) :
    Timed w (liftGap H rank gap) (tick H) := by
  exact StrictTransfer.Proof.to_times w h hh rank hr hb

theorem lift_injective {V : Type*} {H : ℕ} (rank gap : V → ℕ) (hr : Function.Injective rank)
    (hb : ∀ x, rank x < H) : Function.Injective (liftGap H rank gap) := by
  exact StrictTransfer.Proof.lift_injective rank gap hr hb

theorem timed_iff {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k) [DecidableLT V] {H : ℕ} (hh : 0 < H)
    (rank : V → ℕ) (hr : StrictMono rank)
    (hb : ∀ x, 0 < rank x ∧ rank x < H) :
    Ordered w ↔ ∃ birth date, Timed w birth date := by
  exact StrictTransfer.Proof.timed_iff w hh rank hr hb

theorem merged {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (i : Fin k) (a : V) :
    jump w i a ≤ (w i).2 ↔ a ≤ (w i).1 ∨ a ≤ (w i).2 := by
  exact StrictTransfer.Proof.merged w i a

theorem stable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (ht : TreeOrder V)
    {g h : V → ℕ}
    (hg : Calendar w g) (hh : Calendar w h) {x : V} {i : Fin k}
    (lo : g x ≤ i.val) (hi : i.val < h x) (a : V) : jump w i a ≤ x ↔ a ≤ x := by
  exact StrictTransfer.Proof.stable w ht hg hh lo hi a

theorem along {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (ht : TreeOrder V)
    {g h : V → ℕ} (hg : Calendar w g) (hh : Calendar w h)
    (x a : V) (m : ℕ) (lo : g x ≤ m) (hi : m ≤ h x) :
    location w a m ≤ x ↔ location w a (g x) ≤ x := by
  exact StrictTransfer.Proof.along w ht hg hh x a m lo hi

theorem invariant {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    [Fintype L] (leaf : L → V) (ht : TreeOrder V) {g h : V → ℕ}
    (hg : Calendar w g) (hh : Calendar w h) :
    atVertex w leaf g = atVertex w leaf h := by
  exact StrictTransfer.Proof.invariant w leaf ht hg hh

theorem recognize_iff {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    [Fintype L] (leaf : L → V) [Fintype V] [DecidableEq L] [DecidableLT V] (ht : TreeOrder V) (root : V)
    (goal : Finset (Finset L)) :
    Recognizes w leaf root goal ↔ Displays w leaf root goal := by
  exact StrictTransfer.Proof.recognize_iff w leaf ht root goal

theorem hit_spec {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V] [Fintype L]
    [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V) (k : ℕ) :
    hit leaf root goal k = true ↔ feasible leaf root goal k := by
  exact StrictTransfer.Proof.hit_spec leaf root goal ht k

theorem candidates_spec {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V]
    [Fintype L] [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V)
    (b k : ℕ) :
    k ∈ candidates leaf root goal b ↔
      k = b+1 ∨ (k ≤ b ∧ feasible leaf root goal k) := by
  exact StrictTransfer.Proof.candidates_spec leaf root goal ht b k

theorem budget {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V] [Fintype L]
    [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V) (b m : ℕ)
    (hm : m ≤ b) :
    best leaf root goal b ≤ m ↔ ∃ k ≤ m, feasible leaf root goal k := by
  exact StrictTransfer.Proof.budget leaf root goal ht b m hm

theorem best_result {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V] [Fintype V] [Fintype L]
    [DecidableEq L] (leaf : L → V) (root : V) (goal : Finset (Finset L)) (ht : TreeOrder V) (b : ℕ) :
    let m := best leaf root goal b
    (m = b+1 ∧ ∀ k ≤ b, ¬ feasible leaf root goal k) ∨
    (m ≤ b ∧ feasible leaf root goal m ∧ ∀ k, feasible leaf root goal k → m ≤ k) := by
  exact StrictTransfer.Proof.best_result leaf root goal ht b

theorem stationary {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    (leaf : L → V) (ht : TreeOrder V) {gap : V → ℕ} (hg : Calendar w gap)
    (x : V) (s : Finset L) (ha : ∀ i, ¬ onRoute leaf x s (w i).1)
    (t : L) (hmem : t ∈ s) (hx : leaf t ≤ x) (n : ℕ) (hn : n ≤ gap x) :
    location w (leaf t) n = leaf t := by
  exact StrictTransfer.Proof.stationary w leaf ht hg x s ha t hmem hx n hn

theorem unchanged {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    (leaf : L → V) [Fintype L] (ht : TreeOrder V) {gap : V → ℕ} (hg : Calendar w gap)
    (x : V) (s : Finset L) (ha : ∀ i, ¬ onRoute leaf x s (w i).1)
    (y : V) (hxy : y ≤ x) (t : L) (hs : t ∈ s) (hx : leaf t ≤ x) :
    t ∈ atVertex w leaf gap y ↔ leaf t ≤ y := by
  exact StrictTransfer.Proof.unchanged w leaf ht hg x s ha y hxy t hs hx

theorem obstruction {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    (leaf : L → V) [Fintype V] [Fintype L] [DecidableEq L] (ht : TreeOrder V) (root : V)
    (goal : Finset (Finset L))
    (he : Displays w leaf root goal) (x y : V) (hy : y ≤ x) (a b c : L)
    (ha : leaf a ≤ y) (hb : leaf b ≤ y) (hc : leaf c ≤ x) (hcy : ¬ leaf c ≤ y)
    (miss : ∀ C ∈ goal, a ∈ C → b ∈ C → c ∈ C) :
    ∃ i, onRoute leaf x {a,b,c} (w i).1 := by
  exact StrictTransfer.Proof.obstruction w leaf ht root goal he x y hy a b c ha hb hc hcy miss

theorem packing {V : Type*} {k : ℕ} (w : Word V k) {I : Type*} [Fintype I] (path : I → V → Prop)
    (hd : ∀ i j x, path i x → path j x → i = j)
    (hh : ∀ p, ∃ i : Fin k, path p (w i).1) : Fintype.card I ≤ k := by
  exact StrictTransfer.Proof.packing w path hd hh

theorem sample_order : TreeOrder Sample := by
  exact StrictTransfer.Proof.sample_order

theorem extended_order : TreeOrder Full := by
  exact StrictTransfer.Proof.extended_order

theorem reject_one : ∀ r d, tryOne r d = false := by
  exact StrictTransfer.Proof.reject_one

theorem sampled_witness : Recognizes twice tip top geneTree := by
  exact StrictTransfer.Proof.sampled_witness

theorem ghost_witness : Recognizes once embedTip fullTop geneTree := by
  exact StrictTransfer.Proof.ghost_witness

theorem sampled_zero :
    family (fun i : Fin 0 => Fin.elim0 i : Word Sample 0) tip (fun _ => 0) ≠ geneTree := by
  exact StrictTransfer.Proof.sampled_zero

theorem ghost_zero :
    family (fun i : Fin 0 => Fin.elim0 i : Word Full 0) embedTip (fun _ => 0) ≠ geneTree := by
  exact StrictTransfer.Proof.ghost_zero

theorem no_single : ¬feasible tip top geneTree 1 := by
  exact StrictTransfer.Proof.no_single

theorem sampled_minimum : best tip top geneTree 2 = 2 := by
  exact StrictTransfer.Proof.sampled_minimum

theorem extended_minimum : best embedTip fullTop geneTree 1 = 1 := by
  exact StrictTransfer.Proof.extended_minimum

theorem origin {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) (v : V) (n : ℕ) :
    location w v n = v ∨ ∃ i : Fin k, i.val < n ∧ location w v n = (w i).2 := by
  exact StrictTransfer.Proof.origin w v n

theorem witnesses {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k) {L : Type*}
    [Fintype L] (leaf : L → V) [DecidableEq V] (hu : Useful w leaf) (pick : Fin k → V)
    (hp : ∀ i, pick i ≤ (w i).2) :
    ∀ i x, Touch w i x → Marked (anchors leaf pick) x := by
  exact StrictTransfer.Proof.witnesses w leaf hu pick hp

theorem ghost_budget {V L : Type*} [Fintype L] (leaf : L → V) [DecidableEq V] {k : ℕ} (pick : Fin k → V) :
    (anchors leaf pick \ univ.image leaf).card ≤ k := by
  exact StrictTransfer.Proof.ghost_budget leaf pick

theorem double_mem {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V) (i : I) (x : V)
    (b : Bool) :
    (x,b) ∈ doubleBags B donors i ↔ x ∈ B i ∨ b = true ∧ x ∈ donors := by
  exact StrictTransfer.Proof.double_mem B donors i x b

theorem double_capacity {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V) (i : I) :
    (doubleBags B donors i).card ≤ (B i).card + (B i).card + donors.card := by
  exact StrictTransfer.Proof.double_capacity B donors i

theorem double_traces {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)
    {between : I → I → I → Prop} (h : traces between B) :
    traces between (doubleBags B donors) := by
  exact StrictTransfer.Proof.double_traces B donors h

theorem vertical {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V) (x y : V)
    (h : together B x y) (b : Bool) :
    together (doubleBags B donors) (x,b) (y,b) := by
  exact StrictTransfer.Proof.vertical B donors x y h b

theorem matching {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)
    {between : I → I → I → Prop} (h : traces between B) (x : V) :
    together (doubleBags B donors) (x,false) (x,true) := by
  exact StrictTransfer.Proof.matching B donors h x

theorem horizontal {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)
    {between : I → I → I → Prop} (h : traces between B) (x y : V)
    (hy : y ∈ donors) : together (doubleBags B donors) (x,true) (y,true) := by
  exact StrictTransfer.Proof.horizontal B donors h x y hy

end StrictTransfer
