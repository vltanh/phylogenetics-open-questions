module
public import CrossingDeletion.Results
public section

namespace CrossingDeletionChallenge
open CrossingDeletion

theorem crossing_obstruction (s t : Word) (ka kb : ℕ) (x : Conflict) (ps : List Pair)
    (hs : Valid s) (ht : Valid t) (hn : Nested t) (hx : Crosses s x)
    (hp : Alignment s t ps ka kb) :
    ∃ i ∈ x.ends, i ∉ ps.map Prod.fst :=
  CrossingDeletion.crossing_obstruction s t ka kb x ps hs ht hn hx hp

theorem mixed_correct (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) (hn : Nested t) :
    mixed oracle t kb ka s ↔ Feasible s t ka kb :=
  CrossingDeletion.mixed_correct oracle base s t ka kb hs ht hn

theorem nested_leaf_charge (s : Word) (ka kb : ℕ) :
    leafCharge kb ka s ≤ 4^ka * 3^kb :=
  CrossingDeletion.nested_leaf_charge s ka kb

theorem choice_count (s t : Word) (ka kb : ℕ) (e : Pair)
    (hs : Valid s) (ht : Valid t) (hl : e.1 ∈ t.pos) (hr : e.2 ∈ t.pos) (he : t.arc e.1 e.2) :
    (Choices s t ka kb e).length ≤ ka + kb + 3 :=
  CrossingDeletion.choice_count s t ka kb e hs ht hl hr he

theorem cover_reduction (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (edges : List Pair)
    (hs : Valid s) (ht : Valid t) (hc : Cover t edges) :
    Feasible s t ka kb ↔ ∃ picks : List (Pair × Choice),
      picks.map Prod.fst = edges ∧ Specification s t ka kb picks ∧
      Reduced oracle s t ka kb picks :=
  CrossingDeletion.cover_reduction oracle base s t ka kb edges hs ht hc

open Finset CrossingDeletion.Net
open scoped Classical

theorem band_criterion (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    Feasible s t ka kb ↔ instanceOK s t ka kb :=
  CrossingDeletion.band_criterion s t ka kb hs ht

theorem labelling_reduction (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    ∃ G : Net Point Label,
      G.dom = Sum.elim (palette s t (ka+kb)) (palette t s (ka+kb)) ∧
      G.adj = joined s t (ka+kb) ∧ G.rule = relation s t (ka+kb) ∧
      G.cost = expense ∧ G.reg = (fun _ a => a.2 = false) ∧
      (∀ x ∈ points s t, (G.dom x).card ≤ 4*(ka+kb)+3 ∧
        ((points s t).filter (G.adj x)).card ≤ 6*(ka+kb)+3) ∧
      (∀ a, limits ka kb (G.bill (points s t) a) →
        (G.exceptional (points s t) a).card ≤ 2*quota (ka+kb)) ∧
      (Feasible s t ka kb ↔ ∃ a, G.fits (points s t) a ∧ limits ka kb (G.bill (points s t) a)) :=
  CrossingDeletion.labelling_reduction s t ka kb hs ht

theorem regular_bound {V L : Type} (G : Net V L) (S : Finset V) (h : G.connected S) (x : V) (hx : x ∈ S)
    (F : Finset (V → L))
    (hf : ∀ f ∈ F, G.fits S f ∧ ∀ i ∈ S, G.reg i (f i))
    (distinct : ∀ f ∈ F, ∀ g ∈ F, (∀ y ∈ S, f y = g y) → f = g) :
    F.card ≤ (G.dom x).card :=
  CrossingDeletion.Net.regular_bound G S h x hx F hf distinct

theorem contracted_force {V L : Type} (G : Net V L) (U : Finset V) (x y : V) (a : L) (f g : V → L)
    (h : G.connected U) (hy : y ∈ U) (edge : G.adj x y) (d : a ∈ G.dom x) (r : G.reg x a)
    (hf : G.fits U f) (hg : G.fits U g)
    (rf : ∀ z ∈ U, G.reg z (f z)) (rg : ∀ z ∈ U, G.reg z (g z))
    (p : G.rule x y a (f y)) (q : G.rule x y a (g y)) :
    ∀ z ∈ U, f z = g z :=
  CrossingDeletion.Net.contracted_force G U x y a f g h hy edge d r hf hg rf rg p q

theorem patch_key {V L : Type} [DecidableEq V] (G : Net V L) (S U A T : Finset V) (f g : V → L)
    (border : G.boundary S U A) (keep : T ∩ U ⊆ A)
    (hf : G.fits S f) (hg : G.fits U g) (key : G.sameKey U A f g) :
    G.fits S (patch U f g) ∧ G.sameKey S T f (patch U f g) :=
  CrossingDeletion.Net.patch_key G S U A T f g border keep hf hg key

theorem shrink {V L : Type} [DecidableEq V] (G : Net V L) (S U A T : Finset V) (F : Finset (V → L)) (k : ℕ)
    (border : G.boundary S U A) (keep : T ∩ U ⊆ A)
    (small : ∀ g ∈ F, (G.exceptional U g).card ≤ k)
    (answers : ∀ f, G.fits S f → (G.exceptional S f).card ≤ k →
      ∃ g ∈ F, G.fits U g ∧ G.sameKey U A f g) :
    (G.rareSet U F).card ≤ F.card*k ∧
    ∀ f, G.fits S f → (G.exceptional S f).card ≤ k →
      ∃ h, G.fits S h ∧ G.sameKey S T f h ∧ G.exceptional U h ⊆ G.rareSet U F :=
  CrossingDeletion.Net.shrink G S U A T F k border keep small answers

theorem blocks_bound {V L : Type} [DecidableEq V] (G : Net V L) (S B : Finset V) (parts : Finset (Finset V)) (d : ℕ)
    (h : G.connected S) (sub : B ⊆ S)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d)
    (hp : ∀ A ∈ parts, G.block (S \ B) A)
    (sep : ∀ A ∈ parts, ∀ U ∈ parts, ∀ x ∈ A, x ∈ U → A = U) :
    parts.card ≤ 1+B.card*d :=
  CrossingDeletion.Net.blocks_bound G S B parts d h sub hd hp sep

theorem large {V L : Type} [DecidableEq V] (G : Net V L) (S B : Finset V) (parts : Finset (Finset V)) (k d q : ℕ)
    (h : G.connected S) (sub : B ⊆ S) (hb : B.card ≤ k)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d)
    (hp : ∀ A ∈ parts, G.block (S \ B) A)
    (sep : ∀ A ∈ parts, ∀ U ∈ parts, ∀ x ∈ A, x ∈ U → A = U)
    (cover : ∀ x ∈ S \ B, ∃ A ∈ parts, x ∈ A)
    (unique : ∀ A ∈ parts, ∀ U ∈ parts, q < A.card → q < U.card → A = U)
    (big : restBound k d q < S.card) :
    ∃ A ∈ parts, q < A.card ∧ (S \ A).card ≤ restBound k d q :=
  CrossingDeletion.Net.large G S B parts k d q h sub hb hd hp sep cover unique big

theorem paint {V L : Type} [DecidableEq V] (G : Net V L) (S B A : Finset V) (q d : ℕ)
    (big : G.block (S \ B) A) (hq : q < A.card)
    (hd : ∀ z ∈ B, (S.filter (G.adj z)).card ≤ d) :
    ∃ U ⊆ A, U.card ≤ (1+B.card*d)*(q+1) ∧
    ∀ W, U ⊆ W → (G.centres W q).Nonempty ∧ A ∩ G.outside S B ⊆ G.centres W q :=
  CrossingDeletion.Net.paint G S B A q d big hq hd

theorem isolate {V L : Type} [DecidableEq V] {U : Finset V} (G : Net V L) (S B A T : Finset V)
    (big : G.block (S \ B) A) (wall : A ∩ G.outside S B ⊆ T)
    (part : G.block (S \ T) U) :
    U ⊆ S \ B ∨ U.card ≤ (S \ A).card :=
  CrossingDeletion.Net.isolate G S B A T big wall part

theorem majority_iff {V L : Type} [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I] (G : Net V L) (S : Finset V) (P : I → Finset V)
    (x y : V) (k d : ℕ) (f : V → L) (b : L)
    (hf : G.fits S f) (he : (G.exceptional S f).card ≤ k)
    (many : 2*(k*d) < Fintype.card I)
    (paths : ∀ i, P i ⊆ S ∧ G.connected (P i) ∧ x ∈ P i ∧ y ∈ P i)
    (load : ∀ z ∈ G.exceptional S f, (univ.filter fun i => z ∈ P i).card ≤ d) :
    G.majority P x y (f x) b (k*d) ↔ f y = b :=
  CrossingDeletion.Net.majority_iff G S P x y k d f b hf he many paths load

theorem combine {V L : Type} [DecidableEq V] (G : Net V L) (A S : Finset V) (f : V → L) (parts : Finset (Finset V))
    (g : Finset V → V → L) (ha : A ⊆ S) (hf : G.fits A f)
    (hp : ∀ U ∈ parts, G.block (S \ A) U)
    (sep : ∀ U ∈ parts, ∀ W ∈ parts, ∀ x ∈ U, x ∈ W → U = W)
    (cover : ∀ x ∈ S \ A, ∃ U ∈ parts, x ∈ U)
    (localFit : ∀ U ∈ parts, G.fits U (g U))
    (cross : ∀ U ∈ parts, ∀ x ∈ U, ∀ y ∈ A, G.adj x y →
      G.rule x y (g U x) (f y) ∧ G.rule y x (f y) (g U x)) :
    ∃ h, G.fits S h ∧ (∀ x ∈ A, h x = f x) ∧ (∀ U ∈ parts, ∀ x ∈ U, h x = g U x) ∧
      ∀ i, G.bill S h i = G.bill A f i + ∑ U ∈ parts, G.bill U (g U) i :=
  CrossingDeletion.Net.combine G A S f parts g ha hf hp sep cover localFit cross

theorem recursion_work (n s q : ℕ) (hs : q < s) (ht : q < n - s) :
    (s - q) + ((n - s + q) - q) = n - q ∧ q < n - s + q ∧ n - s + q < n :=
  CrossingDeletion.Net.recursion_work n s q hs ht

end CrossingDeletionChallenge
