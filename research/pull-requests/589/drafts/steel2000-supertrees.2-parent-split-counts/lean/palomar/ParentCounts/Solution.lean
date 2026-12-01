module
public import ParentCounts.Results
public noncomputable section

namespace ParentCountsChallenge
open ParentCounts Finset

theorem local_test (x : Side) (o : ℕ) (gs : List Source) (h : Hierarchy)
    (hx : 3 ≤ x.card) (ht : topology x o h) (hv : validInput x gs) :
    (∀ g ∈ gs, displays h g) ↔
      ∀ s ∈ h, 1 < s.card → allowed gs (atVertex x s h) :=
  ParentCounts.local_test x o gs h hx ht hv

theorem terminal_count (x s : Side) (gs : List Source) (mode : Bool) (k : ℕ)
    (h : s.card = 1) : inside x gs mode k s = 1 :=
  ParentCounts.terminal_count x s gs mode k h

theorem inside_step (x s : Side) (gs : List Source) (mode : Bool) (k : ℕ)
    (h : s.card ≠ 1) :
    inside x gs mode (k+1) s =
      ∑ c ∈ arcs x gs mode s, ∏ a ∈ c, inside x gs mode k a :=
  ParentCounts.inside_step x s gs mode k h

theorem parent_count (x : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs) :
    (parents x o gs mode).card = ways x gs mode (x.erase o) :=
  ParentCounts.parent_count x o gs mode hx ho hv

theorem split_count (x s : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs)
    (hs : s.Nonempty) (hsub : s ⊆ x.erase o) :
    support (parents x o gs mode) s =
      ways x gs mode s * outside x o gs mode x.card s :=
  ParentCounts.split_count x s o gs mode hx ho hv hs hsub

theorem threshold_counts (x s : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs)
    (hs : s.Nonempty) (hsub : s ⊆ x.erase o) :
    let p := parents x o gs mode
    let n := ways x gs mode (x.erase o)
    let v := ways x gs mode s * outside x o gs mode x.card s
    (0 < p.card ∧ support p s = p.card ↔ 0 < n ∧ v = n) ∧
    (2 * support p s > p.card ↔ 2 * v > n) :=
  ParentCounts.threshold_counts x s o gs mode hx ho hv hs hsub

theorem prefix_degree {m : ℕ} (k : Side) (ys : Fin m → Side) (rs : Fin m → Finset Hierarchy)
    (w : Fin m → ℝ) (h : Fin m → ℕ) (f : k → ℕ)
    (hc : cover k ys w) (hp : permittedPrefix ys rs f)
    (hr : ∀ i, ∀ c ∈ rs i, c.card ≤ h i) :
    (((Finset.univ.image f).card : ℕ) : ℝ) ≤ ∑ i : Fin m, (h i : ℝ) * w i :=
  ParentCounts.prefix_degree k ys rs w h f hc hp hr

theorem prefix_count_bound {m : ℕ} (k : Side) (ys : Fin m → Side) (rs : Fin m → Finset Hierarchy)
    (w : Fin m → ℝ) (h : Fin m → ℕ) (d : ℕ) (p : Finset (k → ℕ))
    (hc : cover k ys w) (hd : 0 < d)
    (hr : ∀ i, ∀ c ∈ rs i, c.card ≤ h i)
    (hp : ∀ f ∈ p, permittedPrefix ys rs f ∧ canonical f ∧ ∀ t, f t < d) :
    (p.card : ℝ) ≤ ∏ i : Fin m, ((rs i).card * (d:ℝ) ^ h i) ^ w i :=
  ParentCounts.prefix_count_bound k ys rs w h d p hc hd hr hp

theorem spine_count (u v : ℕ) (a b : List ℕ) (mode : Bool)
    (hs : spineValid u v a b) :
    (parents (spineTaxa u v a b) u (spineInputs u v a b) mode).card =
    delannoy (diagonal mode) a.length b.length :=
  ParentCounts.spine_count u v a b mode hs

theorem delannoy_closed (c p q : ℕ) :
    delannoy c p q = ∑ k ∈ Finset.range (min p q + 1),
      Nat.choose p k * Nat.choose q k * (1+c)^k :=
  ParentCounts.delannoy_closed c p q

theorem spine_split (u v : ℕ) (a b : List ℕ) (mode : Bool) (hs : spineValid u v a b)
    (i j : ℕ) (hi : i ≤ a.length) (hj : j ≤ b.length)
    (hlo : 0 < i+j) (hhi : i+j < a.length+b.length) :
    support (parents (spineTaxa u v a b) u (spineInputs u v a b) mode) (spineTail v a b i j) =
      delannoy (diagonal mode) i j * delannoy (diagonal mode) (a.length-i) (b.length-j) :=
  ParentCounts.spine_split u v a b mode hs i j hi hj hlo hhi

theorem cherry_count (u v : ℕ) (a b : List ℕ) (mode : Bool) (hs : spineValid u v a b)
    (i : Fin a.length) (j : Fin b.length) :
    support (parents (spineTaxa u v a b) u (spineInputs u v a b) mode) {a.get i, b.get j} =
      delannoy (diagonal mode) i.val j.val *
      delannoy (diagonal mode) (a.length-i.val-1) (b.length-j.val-1) :=
  ParentCounts.cherry_count u v a b mode hs i j

theorem spine_exhaustive (u v : ℕ) (a b : List ℕ) (mode : Bool) (hs : spineValid u v a b)
    (s : Side) (hn : 1 < s.card) (hm : 1 < ((spineTaxa u v a b) \ s).card)
    (hp : 0 < support (parents (spineTaxa u v a b) u (spineInputs u v a b) mode) s) :
    (∃ i ≤ a.length, ∃ j ≤ b.length, s = spineTail v a b i j) ∨
    (∃ i : Fin a.length, ∃ j : Fin b.length, s = {a.get i,b.get j}) :=
  ParentCounts.spine_exhaustive u v a b mode hs s hn hm hp

theorem marker_size (x : Side) (z a b : ℕ) :
    (marker x z a b).card ≤ (x.erase z).card :=
  ParentCounts.marker_size x z a b

theorem marker_reduction (x : Side) (z a b : ℕ) (qs : Finset Split) (mode : Bool)
    (hx : 4 ≤ x.card) (hz : z ∈ x) (ha : a ∉ x) (hb : b ∉ x) (hab : a ≠ b)
    (hq : ruleInput x qs) :
    let old := parentsForRules x z qs mode
    let new := parentsForRules (insert a (insert b x)) z (qs ∪ marker x z a b) mode
    (old.Nonempty ↔ new.Nonempty) ∧ support new {a,b} = new.card :=
  ParentCounts.marker_reduction x z a b qs mode hx hz ha hb hab hq

theorem marker_consensus (x : Side) (z a b : ℕ) (qs : Finset Split) (mode : Bool)
    (hx : 4 ≤ x.card) (hz : z ∈ x) (ha : a ∉ x) (hb : b ∉ x) (hab : a ≠ b)
    (hq : ruleInput x qs) :
    let old := parentsForRules x z qs mode
    let new := parentsForRules (insert a (insert b x)) z (qs ∪ marker x z a b) mode
    (old.Nonempty ↔ 0 < new.card ∧ support new {a,b} = new.card) ∧
    (old.Nonempty ↔ new.card < 2 * support new {a,b}) :=
  ParentCounts.marker_consensus x z a b qs mode hx hz ha hb hab hq

theorem uniqueness_strict (x : Side) (o : ℕ) (qs : Finset Split) (t : Hierarchy) (mode : Bool)
    (hx : 4 ≤ x.card) (hq : ruleInput x qs) (ht : t ∈ parentsForRules x o qs true) :
    (strictSystem (parentsForRules x o qs mode) t = t) ↔
      parentsForRules x o qs true = {t} :=
  ParentCounts.uniqueness_strict x o qs t mode hx hq ht

end ParentCountsChallenge
