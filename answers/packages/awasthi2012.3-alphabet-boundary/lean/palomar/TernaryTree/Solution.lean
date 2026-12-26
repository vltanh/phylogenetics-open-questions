module
public import TernaryTree.Decode
public section

namespace TernaryTreeChallenge
open TernaryTree Finset

theorem exclude (t f : Family) (s a b u : Block) (ht : TernaryTree.Tree t)
    (g : Group t f s a b) (ns : s ∉ t) (h : Straddles u a b)
    (small : u ⊂ s) : u ∉ t ∧ ¬Gap t f u :=
  TernaryTree.exclude t f s a b u ht g ns h small

theorem descend (t f : Family) (s a b u p q w : Block) (ht : TernaryTree.Tree t)
    (g : Group t f s a b) (h : Straddles u a b) (small : u ⊂ s)
    (pair : Group t f u p q) (child : Straddles w p q) : Straddles w a b :=
  TernaryTree.descend t f s a b u p q w ht g h small pair child

theorem witness (t f bad : Family) (s a b : Block) (ht : TernaryTree.Tree t)
    (red : Reduced t f bad) (g : Group t f s a b) (ns : s ∉ t)
    (start : ∃ w ∈ f, w ⊂ s ∧ Straddles w a b) :
    ∃ w ∈ bad, w ∈ f ∧ w ⊂ s ∧ Straddles w a b :=
  TernaryTree.witness t f bad s a b ht red g ns start

theorem gap_shape (t f : Family) (s d : Block) (ht : TernaryTree.Tree t) (dt : d ∈ t)
    (g : Gap t f s) (cross : Cross s d) :
    ∃ p ∈ t, ∃ q ∈ t, q ⊆ d ∧ d ⊆ p ∧ q.Nonempty ∧
        s = p \ q ∧ (p ∈ f ∨ q ∈ f) :=
  TernaryTree.gap_shape t f s d ht dt g cross

theorem gap_hit (t f : Family) (s u d : Block) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (dt : d ∈ t) (sf : s ∈ f) (fu : u ∈ f) (gs : Gap t f s) (gu : Gap t f u)
    (cs : Cross s d) (cu : Cross u d) (low : u.card ≤ s.card)
    (x y : ℕ) (xs : x ∈ s) (ys : y ∈ s) (xd : x ∈ d) (yd : y ∉ d) :
    u ⊆ s ∧ (x ∈ u ∨ y ∈ u) :=
  TernaryTree.gap_hit t f s u d ht hf dt sf fu gs gu cs cu low x y xs ys xd yd

theorem group_hit (t f bad : Family) (s d : Block) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (dt : d ∈ t) (red : Reduced t f bad) (force : Forced t f s) (cross : Cross s d)
    (x y : ℕ) (xs : x ∈ s) (ys : y ∈ s) (xd : x ∈ d) (yd : y ∉ d) :
    ∃ w ∈ bad, w ⊆ s ∧ (x ∈ w ∨ y ∈ w) :=
  TernaryTree.group_hit t f bad s d ht hf dt red force cross x y xs ys xd yd

theorem separator (t f bad : Family) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (red : Reduced t f bad) (d : Block) (dt : d ∈ t) :
    ∃ m : Family, m ⊆ f ∧ m.card ≤ 2 ∧ Hits f d (bad ∪ m) :=
  TernaryTree.separator t f bad ht hf red d dt

theorem palette (t f bad : Family) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (bf : bad ⊆ f) (red : Reduced t f bad) (d : Block) (changes : Family)
    (ct : changes ⊆ t) (separates : ∀ x ∈ d, ∀ y, y ∉ d →
      ∃ u ∈ changes, (x ∈ u ∧ y ∉ u) ∨ (y ∈ u ∧ x ∉ u)) :
    ∃ m : Family, m ⊆ f ∧ m.card ≤ bad.card + 2*changes.card ∧ Hits f d m :=
  TernaryTree.palette t f bad ht hf bf red d changes ct separates

theorem nested {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ⊆ d) : a ⊆ b :=
  TernaryTree.nested bags t c d a b ha hb i

theorem separate {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ∩ d = ∅) : a ∩ b = ∅ :=
  TernaryTree.separate bags t c d a b ha hb i

theorem least_exists {P B : Type} [DecidableEq P] [Fintype P] [Fintype B]
    (bags : B → Finset P) (t c : Finset P) (i : c ⊆ t) :
    ∃ s, Least bags t c s :=
  TernaryTree.least_exists bags t c i

theorem switch (t f bad : Family) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (stop : Plan t f bad) : Reduced t f bad :=
  TernaryTree.switch t f bad ht hf stop

theorem side (f : Family) (hf : TernaryTree.Tree f) (non : ∀ a ∈ f, a.Nonempty) (w v : Block) (wf : w ∈ f)
    (vf : v ∈ f) (ne : v ≠ w) (p : ℕ ⊕ Block) (on : Incident f v p) :
    Inside w p ↔ v ⊂ w :=
  TernaryTree.side f hf non w v wf vf ne p on

theorem branch (f : Family) (hf : TernaryTree.Tree f) (non : ∀ a ∈ f, a.Nonempty) (w u v : Block) (child : Child f u w)
    (wf : w ∈ f) (vf : v ∈ f) (ne : v ≠ w)
    (p : ℕ ⊕ Block) (on : Incident f v p) :
    Below u p ↔ v ⊆ u :=
  TernaryTree.branch f hf non w u v child wf vf ne p on

theorem disconnect (f m : Family) (d root : Block) (hf : TernaryTree.Tree f)
    (non : ∀ a ∈ f, a.Nonempty) (r : root ∈ f) (sub : m ⊆ f)
    (hit : Hits f d m) (x y : ℕ) (xr : x ∈ root) (yr : y ∈ root)
    (sing : {x} ∈ f) (xd : x ∈ d) (yd : y ∉ d) :
    ¬ Relation.ReflTransGen (Adj f m) (.inl x) (.inl y) :=
  TernaryTree.disconnect f m d root hf non r sub hit x y xr yr sing xd yd

theorem price {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (f m : Family) (d root : Block) (hf : TernaryTree.Tree f) (non : ∀ a ∈ f, a.Nonempty)
    (r : root ∈ f) (sub : m ⊆ f) (hit : Hits f d m) (sing : ∀ x ∈ root, {x} ∈ f)
    (bags : B → Finset P) (node : B → Block) (inj : Function.Injective node)
    (allNodes : ∀ b, node b ∈ f) (tag : P → ℕ ⊕ Block)
    (inc : ∀ b, ∀ p ∈ bags b, Incident f (node b) (tag p))
    (t c s : Finset P) (a : Least bags t c s)
    (term : ∀ p ∈ t, ∃ x ∈ root, tag p = .inl x ∧ (x ∈ d ↔ p ∈ c)) :
    cost bags s ≤ m.card :=
  TernaryTree.price f m d root hf non r sub hit sing bags node inj allNodes tag inc t c s a term

theorem channel {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (t f bad changes : Family) (d root : Block)
    (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f) (bf : bad ⊆ f) (red : Plan t f bad)
    (ct : changes ⊆ t) (separates : ∀ x ∈ d, ∀ y, y ∉ d →
      ∃ u ∈ changes, (x ∈ u ∧ y ∉ u) ∨ (y ∈ u ∧ x ∉ u))
    (non : ∀ a ∈ f, a.Nonempty) (r : root ∈ f) (sing : ∀ x ∈ root, {x} ∈ f)
    (bags : B → Finset P) (node : B → Block) (inj : Function.Injective node)
    (allNodes : ∀ b, node b ∈ f) (tag : P → ℕ ⊕ Block)
    (inc : ∀ b, ∀ p ∈ bags b, Incident f (node b) (tag p))
    (term colour : Finset P) (sub : colour ⊆ term)
    (coding : ∀ p ∈ term, ∃ x ∈ root, tag p = .inl x ∧ (x ∈ d ↔ p ∈ colour)) :
    ∃ side : Finset P, Least bags term colour side ∧
      cost bags side ≤ bad.card + 2*changes.card :=
  TernaryTree.channel t f bad changes d root ht hf bf red ct separates non r sing bags node inj allNodes tag inc term colour sub coding

theorem obstruction_budget {I : Type} [DecidableEq I] (bad removed : Finset I)
    (n q : ℕ) (packs : Fin n → Finset I)
    (size : ∀ i, (packs i).card ≤ 3)
    (cover : removed = univ.biUnion packs)
    (dis : ∀ i j, i ≠ j → Disjoint (packs i) (packs j))
    (hit : ∀ i, ∃ x ∈ packs i, x ∈ bad) (cap : bad.card ≤ q) :
    removed.card ≤ 3*q :=
  TernaryTree.obstruction_budget bad removed n q packs size cover dis hit cap

theorem quadratic {I : Type} [Fintype I] (b q extra removed h c : ℕ)
    (dist count : I → ℕ) (del : removed ≤ 3*q) (scope : h ≤ 2*removed + q + extra)
    (total : ∑ i, dist i ≤ 2*h) (tube : ∀ i, count i ≤ 2*q + 2*h)
    (build : c ≤ b + ∑ i, dist i * count i) :
    c ≤ b + 2*(7*q+extra)*(2*q+2*(7*q+extra)) ∧
      (extra = 0 → c ≤ b + 224*q^2) :=
  TernaryTree.quadratic b q extra removed h c dist count del scope total tube build

theorem projection {I : Type} [Fintype I] (opt length : ℕ)
    (price : I → ℕ) (span : ∀ i, opt ≤ price i) (add : ∑ i, price i = length) :
    Fintype.card I * opt ≤ length :=
  TernaryTree.projection opt length price span add

theorem replication (b q t opt : ℕ) (lower : t*(b+q) ≤ opt) (upper : opt ≤ t*(b+q)) :
    opt = t*b + t*q :=
  TernaryTree.replication b q t opt lower upper

theorem threshold (b q t opt answer slack : ℕ) (h : opt = t*b + t*q) (feas : opt ≤ answer)
    (small : slack < t) (yes : q = 0 → answer ≤ t*b + slack) :
    answer < t*b + t ↔ q = 0 :=
  TernaryTree.threshold b q t opt answer slack h feas small yes

theorem amplify (n c k : ℕ) (hn : 0 < n) (hk : 0 < k) (slack : ℕ)
    (bound : slack^k ≤ c * ((c+1)*n^(k-1))^(k-1)*n^(k-1)) :
    slack < (c+1)*n^(k-1) :=
  TernaryTree.amplify n c k hn hk slack bound

theorem choices (t f bad : Family) (g : Stable t f bad) : Plan t f bad :=
  TernaryTree.choices t f bad g

theorem blocks {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → I × J → A) :
    ∑ e, Hamming (x e) (y e) =
      ∑ i, ∑ e, Hamming (fun j => x e (i,j)) (fun j => y e (i,j)) :=
  TernaryTree.blocks x y

theorem amplify_lower {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → I × J → A) (opt : ℕ)
    (span : ∀ i, opt ≤ ∑ e, Hamming (fun j => x e (i,j)) (fun j => y e (i,j))) :
    Fintype.card I * opt ≤ ∑ e, Hamming (x e) (y e) :=
  TernaryTree.amplify_lower x y opt span

theorem diagonal {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → J → A) :
    (∑ e, Hamming (fun z : I × J => x e z.2) (fun z => y e z.2)) =
      Fintype.card I * ∑ e, Hamming (x e) (y e) :=
  TernaryTree.diagonal (I := I) x y

theorem decode {I A R : Type} [Fintype I] [DecidableEq A] [DecidableEq R]
    (g : (I → A) → R) (x y : I → A) :
    (if g x = g y then 0 else 1) ≤ Hamming x y :=
  TernaryTree.decode g x y

theorem search_bound (b q r excess extra before after : ℕ) (hr : 1 ≤ r)
    (pen : excess ≤ q) (big : extra ≤ (r-1)*q)
    (bound : before ≤ b + 2*(7*excess+extra)*(2*excess+2*(7*excess+extra)))
    (drop : after ≤ before) :
    after ≤ b + 4*(r+6)*(r+7)*q^2 :=
  TernaryTree.search_bound b q r excess extra before after hr pen big bound drop

end TernaryTreeChallenge
