module

public import AnchoredCycle.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace AnchoredCycleChallenge
open AnchoredCycle AnchoredCycle.Sparse AnchoredCycle.Search AnchoredCycle.Opt AnchoredCycle.Window
open Finset
open scoped Classical

theorem legal_iff_windows {α : Type*} [DecidableEq α] {F : Finset (Qnet α)} {U : Finset α}
    (hF : ∀ q ∈ F, support q ∈ U.powersetCard 4) :
    Legal F ↔ ∀ Y ⊆ U, Y.card ≤ 5 → Legal (restrictTo Y F) := by
  exact AnchoredCycle.Window.legal_iff_windows hF

theorem deck_length {α : Type*} [LinearOrder α] {p : Finset α}
    (hp : p.card = 4) : (options p).length = 15 := by
  exact AnchoredCycle.Window.deck_length hp

theorem option_support {α : Type*} [LinearOrder α] {p : Finset α}
    {q : Qnet α} (hq : q ∈ options p) : support q = p := by
  exact AnchoredCycle.Window.option_support hq

theorem choice_iff {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {x : Finset α → Qnet α}
    (hF : Valid U F) :
    (∀ p ∈ U.powersetCard 4, x p ∈ Choice F p) ↔
    (∀ p ∈ U.powersetCard 4, x p ∈ options p) ∧ F ⊆ rows U x := by
  exact AnchoredCycle.Window.choice_iff hF

theorem rows_restrict {α : Type*} [LinearOrder α] {U Y : Finset α} {x : Finset α → Qnet α}
    (h : ∀ p ∈ U.powersetCard 4, x p ∈ options p) (hy : Y ⊆ U) :
    restrictTo Y (rows U x) = rows Y x := by
  exact AnchoredCycle.Window.rows_restrict h hy

theorem chooseAny_spec {β γ : Type*} [DecidableEq β]
    (D : β → List γ) {s : List β} (h : s.Nodup) (x : β → γ)
    (k : (β → γ) → Bool) :
    chooseAny D s x k = true ↔
    ∃ y, (∀ p ∈ s, y p ∈ D p) ∧ (∀ p ∉ s, y p = x p) ∧ k y = true := by
  exact AnchoredCycle.Search.chooseAny_spec D h x k

theorem solve_spec {ι β γ : Type*} [DecidableEq β] {s : ι → List β} {test : ι → (β → γ) → Bool}
    (ht : Local s test) (D : β → List γ) (t : Plan ι)
    (F : Finset β) (x : β → γ) :
    Search.solve s test D t F x = true ↔
    ∃ y, Allowed (slots s t) D F x y ∧ Meets test t y := by
  exact AnchoredCycle.Search.solve_spec ht D t F x

theorem cache_key {ι β γ : Type*} [DecidableEq β] {s : ι → List β} {test : ι → (β → γ) → Bool}
    (ht : Local s test) (D : β → List γ) (t : Plan ι)
    (F : Finset β) (x y : β → γ)
    (he : ∀ p ∈ slots s t, p ∈ F → x p = y p) :
    Search.solve s test D t F x = Search.solve s test D t F y := by
  exact AnchoredCycle.Search.cache_key ht D t F x y he

theorem covers_slots {α : Type*} [LinearOrder α] {U : Finset α} {t : Search.Plan (Finset α)}
    (ht : Covers U t) (p : Finset α) :
    p ∈ Search.slots panels t ↔ p ∈ U.powersetCard 4 := by
  exact AnchoredCycle.Window.covers_slots ht p

theorem test_local {α : Type*} [LinearOrder α] [Fintype α]
    : Search.Local (panels (α := α)) test := by
  exact AnchoredCycle.Window.test_local

theorem legal_meets {α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {t : Search.Plan (Finset α)} {x : Finset α → Qnet α}
    (ht : Covers U t) (h : ∀ p ∈ U.powersetCard 4, x p ∈ options p) :
    Legal (rows U x) ↔ Search.Meets test t x := by
  exact AnchoredCycle.Window.legal_meets ht h

theorem run_spec {α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}
    (hF : Valid U F) (ht : Covers U t) :
    run t F = true ↔ Possible U F := by
  exact AnchoredCycle.Window.run_spec hF ht

theorem mandatory_spec {α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}
    (hF : Valid U F) (ht : Covers U t) (q : Qnet α) :
    mandatory t F q = true ↔ Forced U F q := by
  exact AnchoredCycle.Window.mandatory_spec hF ht q

theorem mem_closure {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {q : Qnet α}
    (h : Possible U F) : q ∈ closure U F ↔ Forced U F q := by
  exact AnchoredCycle.Window.mem_closure h

theorem closure_contains {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)}
    (h : Possible U F) : F ⊆ closure U F := by
  exact AnchoredCycle.Window.closure_contains h

theorem closure_mono {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {G : Finset (Qnet α)}
    (h : F ⊆ G) : closure U F ⊆ closure U G := by
  exact AnchoredCycle.Window.closure_mono h

theorem closure_models {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)} {x : Finset α → Qnet α}
    (h : Possible U F) :
    Extends U (closure U F) x ↔ Extends U F x := by
  exact AnchoredCycle.Window.closure_models h

theorem closure_idempotent {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)}
    (h : Possible U F) :
    closure U (closure U F) = closure U F := by
  exact AnchoredCycle.Window.closure_idempotent h

theorem infer_none {α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}
    (hF : Valid U F) (ht : Covers U t) :
    inferAll U t F = none ↔ ¬ Possible U F := by
  exact AnchoredCycle.Window.infer_none hF ht

theorem infer_some {α : Type*} [LinearOrder α] [Fintype α] {U : Finset α} {F : Finset (Qnet α)} {t : Search.Plan (Finset α)}
    (hF : Valid U F) (ht : Covers U t) (h : Possible U F) :
    inferAll U t F = some (closure U F) := by
  exact AnchoredCycle.Window.infer_some hF ht h

theorem displayed_implies_between {α : Type*}
    {n : Cactus α} {t : Triple α}
    (h : Displays n t) : Between (frontier n) t := by
  exact AnchoredCycle.displayed_implies_between h

theorem singleCycle_displays_iff {α : Type*}
    (l : List α) (t : Triple α) :
    Displays (singleCycle l) t ↔ Between l t := by
  exact AnchoredCycle.singleCycle_displays_iff l t

theorem single_cycle_normal_form {α : Type*}
    [DecidableEq α] {U : Finset α}
    (n : Cactus α) (hn : On U n) (hsize : 3 ≤ U.card) :
    On U (singleCycle (frontier n)) ∧
    ∀ t : Triple α, Displays n t → Displays (singleCycle (frontier n)) t := by
  exact AnchoredCycle.single_cycle_normal_form n hn hsize

theorem compatibility_iff_betweenness {α : Type*}
    [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (hsize : 3 ≤ U.card) :
    (∃ n : Cactus α, On U n ∧ ∀ t ∈ F, Displays n t) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ ∀ t ∈ F, Between l t) := by
  exact AnchoredCycle.compatibility_iff_betweenness U F hsize

theorem networkScore_le_frontier {α : Type*}
    (F : Finset (Triple α)) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (n : Cactus α) :
    networkScore F w n ≤ orderScore F w (frontier n) := by
  exact AnchoredCycle.networkScore_le_frontier F w hw n

theorem singleCycle_score {α : Type*}
    (F : Finset (Triple α)) (w : Triple α → ℚ) (l : List α) :
    networkScore F w (singleCycle l) = orderScore F w l := by
  exact AnchoredCycle.singleCycle_score F w l

theorem weighted_threshold_equivalence {α : Type*}
    [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (hsize : 3 ≤ U.card) (v : ℚ) :
    (∃ n : Cactus α, On U n ∧ v ≤ networkScore F w n) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ v ≤ orderScore F w l) := by
  exact AnchoredCycle.weighted_threshold_equivalence U F w hw hsize v

theorem credit_append {α : Type*}
    [DecidableEq α] {F : Finset (Triple α)} (hF : Proper F)
    (w : Triple α → ℚ) {l : List α} {v : α} (hv : v ∉ l) :
    credit F w (l ++ [v]) = credit F w l + gain F w l.toFinset v := by
  exact AnchoredCycle.Opt.credit_append hF w hv

theorem credit_full {α : Type*}
    {F : Finset (Triple α)} (w : Triple α → ℚ) {l : List α}
    (h : ∀ t ∈ F, t.left ∈ l ∧ t.right ∈ l) :
    credit F w l = orderScore F w l := by
  exact AnchoredCycle.Opt.credit_full w h

theorem solve_optimal {α : Type*} [DecidableEq α] {F : Finset (Triple α)} {U : Finset α}
    (hF : Proper F) (w : Triple α → ℚ)
    (order : List α) (m : ℕ) (hU : U.card = m) (hl : ∀ v ∈ U, v ∈ order) :
    Optimal F w U (Opt.solve F w order m U) := by
  exact AnchoredCycle.Opt.solve_optimal hF w order m hU hl

theorem network_optimum {α : Type*} [DecidableEq α] {F : Finset (Triple α)} {U : Finset α}
    (hF : Proper F) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (order : List α) (hU : 3 ≤ U.card)
    (hl : ∀ v ∈ U, v ∈ order) (ht : ∀ t ∈ F, t.left ∈ U ∧ t.right ∈ U) :
    let p := Opt.solve F w order U.card U
    On U (singleCycle p.1) ∧ networkScore F w (singleCycle p.1) = p.2 ∧
    ∀ n, On U n → networkScore F w n ≤ p.2 := by
  exact AnchoredCycle.Opt.network_optimum hF w hw order hU hl ht

theorem decision {α : Type*} [DecidableEq α] {F : Finset (Triple α)} {U : Finset α}
    (hF : Proper F) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 < w t) (order : List α) (hU : 3 ≤ U.card)
    (hl : ∀ v ∈ U, v ∈ order) (ht : ∀ t ∈ F, t.left ∈ U ∧ t.right ∈ U) :
    (Opt.solve F w order U.card U).2 = ∑ t ∈ F, w t ↔
      ∃ n, On U n ∧ ∀ t ∈ F, Displays n t := by
  exact AnchoredCycle.Opt.decision hF w hw order hU hl ht

theorem sparse_support_closed {α : Type*}
    [DecidableEq α] {F : Finset (CycleQ α)}
    (hs : SparseSupport F) : CL3Closed F := by
  exact AnchoredCycle.sparse_support_closed hs

theorem lift_closed_iff {α : Type*}
    [DecidableEq α] (F : Finset (CycleQ α)) :
    QnetClosed (liftCycles F) ↔ CL3Closed F := by
  exact AnchoredCycle.lift_closed_iff F

theorem fano_support_injective :
    Function.Injective (fun i : Fin 7 => (fanoInput i).support) := by
  exact AnchoredCycle.fano_support_injective

theorem fano_support_intersection (i j : Fin 7) (h : i ≠ j) :
    ((fanoInput i).support ∩ (fanoInput j).support).card = 2 := by
  exact AnchoredCycle.fano_support_intersection i j h

theorem fano_size : fanoSystem.card = 7 := by
  exact AnchoredCycle.fano_size

theorem fano_all_rules_closed : QnetClosed (liftCycles fanoSystem) := by
  exact AnchoredCycle.fano_all_rules_closed

theorem head_not_between {α : Type*}
    {h a c : α} {l : List α} (hn : (h :: l).Nodup) :
    ¬ Between (h :: l) ⟨a,h,c⟩ := by
  exact AnchoredCycle.head_not_between hn

theorem fano_no_network (n : Cactus (Fin 7)) (hn : On Finset.univ n) :
    ¬ ∀ i : Fin 7, Displays n (fanoTriple i) := by
  exact AnchoredCycle.fano_no_network n hn

theorem fano_exact_maximum :
    IsGreatest {s : ℕ | ∃ l : List (Fin 7), l.Perm fanoLabels ∧
      (Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))).card = s} 5 := by
  exact AnchoredCycle.fano_exact_maximum

theorem fano_network_exact_maximum :
    IsGreatest {s : ℚ | ∃ n : Cactus (Fin 7), On Finset.univ n ∧
      networkScore fanoConstraints fanoWeight n = s} 5 := by
  exact AnchoredCycle.fano_network_exact_maximum

theorem numbered_safe (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Color → Fin n → Fin n, Safe d s := by
  exact AnchoredCycle.Sparse.numbered_safe d

theorem escape_exists {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}
    (hs : Safe (2 * d) s) (hn : F.Nonempty) (hc : F.card ≤ d) :
    ∃ a ∈ F, Escape s F a := by
  exact AnchoredCycle.Sparse.escape_exists hs hn hc

theorem private_lower {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}
    (hs : Safe (2 * d) s) (hn : F.Nonempty) (hc : F.card ≤ d) :
    F.card + 2 ≤ (privateTaxa s F).card := by
  exact AnchoredCycle.Sparse.private_lower hs hn hc

theorem hit_once {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α}
    (hs : Safe (2 * d) s) (hd : 2 ≤ d) {a b : α} (hne : a ≠ b) :
    ((block s a) ∩ (block s b)).card ≤ 1 := by
  exact AnchoredCycle.Sparse.hit_once hs hd hne

theorem order_of_fit {α : Type*}
    [Fintype α] {f : α → ℚ} {s : Color → α → α} {F : Finset α}
    (hi : Function.Injective f) (h : Fits s F f) :
    ∃ l, Reads s F l ∧ ∀ a b c, Between l ⟨a,b,c⟩ ↔ middle (f a) (f b) (f c) := by
  exact AnchoredCycle.Sparse.order_of_fit hi h

theorem repair {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α} {f : α → ℚ}
    (hs : Safe (2*d) s) (hc : F.card ≤ d) {a x : α}
    (ha : a ∈ F) (hx : x ∈ block s a) (hp : x ∉ taxa s (F.erase a))
    (hf : Function.Injective f) (h : Fits s (F.erase a) f) :
    ∃ g : α → ℚ, Function.Injective g ∧ Fits s F g ∧ ∀ y, y ≠ x → g y = f y := by
  exact AnchoredCycle.Sparse.repair hs hc ha hx hp hf h

theorem protect {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}
    (hs : Safe (2*d) s) (hc : F.card ≤ d) (Q : Finset α)
    (P : (α → ℚ) → Prop) (stable : ∀ f g, P f → (∀ x ∈ Q, g x = f x) → P g)
    (small : ∀ S ⊆ F, privateTaxa s S ⊆ Q →
      ∃ f : α → ℚ, Function.Injective f ∧ Fits s S f ∧ P f) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s F f ∧ P f := by
  exact AnchoredCycle.Sparse.protect hs hc Q P stable small

theorem local_fit {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}
    (hs : Safe (2*d) s) (hc : F.card ≤ d) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s F f := by
  exact AnchoredCycle.Sparse.local_fit hs hc

theorem anchored_consequence {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α} {a b c : α}
    (hs : Safe (2*d) s) (hc : F.card ≤ d)
    (h : ∀ l, Reads s F l → Between l ⟨a,b,c⟩) : Stated s F a b c := by
  exact AnchoredCycle.Sparse.anchored_consequence hs hc h

theorem breaks_ordered : breaks ordered := by
  exact AnchoredCycle.Sparse.breaks_ordered

theorem breaks_swapped (a b : Bool) : breaks (swapped a b) := by
  exact AnchoredCycle.Sparse.breaks_swapped a b

theorem avoid_pair {α : Type*} [Fintype α] [DecidableEq α] {s : Color → α → α} {k : ℕ} {a b c d g h : α}
    (hs : Safe (2*k) s) (hk : 2 ≤ k) (hn : [a,b,c,d].Nodup)
    (hne : g ≠ h) (he : privateTaxa s {g,h} = {a,b,c,d}) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s {g,h} f ∧ ¬ alternate (f a) (f b) (f c) (f d) := by
  exact AnchoredCycle.Sparse.avoid_pair hs hk hn hne he

theorem unanchored_counterexample {α : Type*} [Fintype α] [DecidableEq α] {s : Color → α → α} {F : Finset α} {k : ℕ} {a b c d : α}
    (hs : Safe (2*k) s) (hc : F.card ≤ k) (hn : [a,b,c,d].Nodup) :
    ∃ l, Reads s F l ∧ ¬ Chord l a b c d := by
  exact AnchoredCycle.Sparse.unanchored_counterexample hs hc hn

theorem impossible {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} [Fintype α] [Nonempty α]
    (hs : Safe (2*d) s) (n : Cactus α) (hn : On Finset.univ n) :
    ¬ ∀ i, Displays n (T s i) := by
  exact AnchoredCycle.Sparse.impossible hs n hn

theorem bounded_premises {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} [Fintype α] [Nonempty α]
    (hs : Safe (2*d) s) (hd : 2 ≤ d) : Barrier d s := by
  exact AnchoredCycle.Sparse.bounded_premises hs hd

theorem no_bounded_rules (d : ℕ) (hd : 3 ≤ d) :
    ∃ n : ℕ, d < n ∧ ∃ s : Color → Fin n → Fin n, Barrier d s := by
  exact AnchoredCycle.Sparse.no_bounded_rules d hd

end AnchoredCycleChallenge
