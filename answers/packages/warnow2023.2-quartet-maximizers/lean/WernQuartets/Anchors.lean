module
public import WernQuartets.LeafRanks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalRanks

variable {α : Type} {R : Rule α} (co : Coherent R)
include co

lemma rev {a b c d : α} (h : Apart a b c d) (e : R a b c d) : R a b d c :=
  co.swap (by grind [Apart]) (co.flip (by grind [Apart]) (co.swap h e))

lemma exclude {a b c d : α} (h : Apart a b c d) (e : R a b c d) : ¬R a d b c :=
  co.thin (by grind [Apart]) (rev co h e)

lemma merge {a b c d u : α} (h : Apart a b c d)
    (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (ud : u ≠ d)
    (e : R a b c u) (f : R a b d u) : R a b c d := by
  rcases co.sat (x := d) (by grind [Apart]) (by grind [Apart]) (by grind [Apart])
      (by grind [Apart]) ud.symm e with h1 | h1
  · exact h1
  rcases co.sat (x := c) (by grind [Apart]) (by grind [Apart]) (by grind [Apart])
      (by grind [Apart]) uc.symm f with h2 | h2
  · exact rev co (by grind [Apart]) h2
  exact (co.thin (by grind [Apart]) h1 h2).elim

lemma before_trans {l u x y z : α} (h : Apart l x z u) (h' : Apart l x y u)
    (yz : y ≠ z) (e : R l x y u) (f : R l y z u) : R l x z u := by
  rcases co.sat h' (x := z) (by grind [Apart]) (by grind [Apart]) yz.symm
      (by grind [Apart]) e with h1 | h1
  · rcases co.sat (x := x) (by grind [Apart]) (by grind [Apart]) (by grind [Apart])
        (by grind [Apart]) (by grind [Apart]) f with h2 | h2
    · exact (co.thin (by grind [Apart]) h1 (rev co (by grind [Apart]) h2)).elim
    · exact h2
  · exact (co.thin (by grind [Apart]) h1 f).elim

variable {r : α → ℕ} {l u : α}
    (least : ∀ x, x ≠ l → r l < r x)
    (most : ∀ x, x ≠ u → r x < r u)
    (strict : ∀ {x y}, Apart l x y u → r x < r y → R l x y u)

include least most strict in
private lemma anchored {x y z : α} (h : Apart l x y z) (xy : r x < r y)
    (xz : r x < r z) : R l x y z := by
  by_cases zu : z = u
  · subst z
    exact strict h xy
  by_cases yu : y = u
  · subst y
    exact rev co (by grind [Apart]) (strict (by grind [Apart]) xz)
  have xu : x ≠ u := by
    intro he
    rw [he] at xy
    exact (most y yu).not_ge xy.le
  have lu : l ≠ u := by
    intro he
    subst u
    exact (least x xu).not_ge (most x xu).le
  apply merge co h lu.symm xu.symm (Ne.symm yu) (Ne.symm zu)
  · exact strict (by grind [Apart]) xy
  · exact strict (by grind [Apart]) xz

include least most strict in
private lemma separated {a b c d : α} (h : Apart a b c d)
    (e : max (r a) (r b) < min (r c) (r d)) : R a b c d := by
  have ac : r a < r c := by omega
  have ad : r a < r d := by omega
  have bc : r b < r c := by omega
  have bd : r b < r d := by omega
  by_cases al : a = l
  · subst a
    exact anchored co least most strict h bc bd
  by_cases bl : b = l
  · subst b
    exact co.flip (by grind [Apart]) (anchored co least most strict (by grind [Apart]) ac ad)
  have cl : c ≠ l := by
    intro he
    rw [he] at ac
    exact (least a al).not_ge ac.le
  have dl : d ≠ l := by
    intro he
    rw [he] at ad
    exact (least a al).not_ge ad.le
  apply co.swap (by grind [Apart])
  apply merge co (by grind [Apart]) (Ne.symm cl) (Ne.symm dl) (Ne.symm al) (Ne.symm bl)
  · exact co.swap (by grind [Apart]) (co.flip (by grind [Apart])
      (anchored co least most strict (by grind [Apart]) ac ad))
  · exact co.swap (by grind [Apart]) (co.flip (by grind [Apart])
      (anchored co least most strict (by grind [Apart]) bc bd))

variable (equal : ∀ {x y}, Apart l x y u → r x = r y → R l u x y)
    (pairs : ∀ {x y z}, x ≠ y → x ≠ z → y ≠ z → r x = r y → r x = r z → False)
include least most strict equal pairs

private lemma tied_anchor {a b z : α} (h : Apart a b l z)
    (e : r a = r b) : R a b l z := by
  have au : a ≠ u := by
    intro he
    subst a
    have := most b (by grind [Apart])
    omega
  have bu : b ≠ u := by
    intro he
    subst b
    have := most a au
    omega
  have lu : l ≠ u := by
    intro he
    subst u
    exact (least a au).not_ge (most a au).le
  have base : R a b l u := co.swap (by grind [Apart]) (equal (by grind [Apart]) e)
  by_cases zu : z = u
  · exact zu.symm ▸ base
  rcases lt_trichotomy (r z) (r a) with lt | eq | gt
  · exact co.swap (by grind [Apart]) (anchored co least most strict (by grind [Apart]) lt (by omega))
  · exact (pairs h.1 (by grind [Apart]) (by grind [Apart]) e eq.symm).elim
  · apply merge co h au.symm bu.symm lu.symm (Ne.symm zu) base
    apply co.swap (by grind [Apart])
    apply merge co (by grind [Apart]) (u := l) (by grind [Apart]) lu
        (by grind [Apart]) (by grind [Apart])
    · exact co.swap (by grind [Apart]) (co.flip (by grind [Apart]) (strict (by grind [Apart]) gt))
    · exact co.swap (by grind [Apart]) (co.flip (by grind [Apart])
        (strict (by grind [Apart]) (by omega)))

private lemma paired {a b c d : α} (h : Apart a b c d) (e : r a = r b) : R a b c d := by
  by_cases cl : c = l
  · subst c
    exact tied_anchor co least most strict equal pairs h e
  by_cases dl : d = l
  · subst d
    exact rev co (by grind [Apart]) (tied_anchor co least most strict equal pairs
      (by grind [Apart]) e)
  have al : a ≠ l := by
    intro he
    subst a
    have := least b (by grind [Apart])
    omega
  have bl : b ≠ l := by
    intro he
    subst b
    have := least a al
    omega
  apply merge co h (Ne.symm al) (Ne.symm bl) (Ne.symm cl) (Ne.symm dl)
  · exact rev co (by grind [Apart]) (tied_anchor co least most strict equal pairs
      (by grind [Apart]) e)
  · exact rev co (by grind [Apart]) (tied_anchor co least most strict equal pairs
      (by grind [Apart]) e)

lemma reconstruct {a b c d : α} (h : Apart a b c d) (e : shape r a b c d) : R a b c d := by
  rcases e with e | e | e | e
  · exact paired co least most strict equal pairs h e
  · exact co.swap (by grind [Apart]) (paired co least most strict equal pairs (by grind [Apart]) e)
  · exact separated co least most strict h e
  · exact co.swap (by grind [Apart]) (separated co least most strict (by grind [Apart]) e)

end LocalRanks
end WernQuartets
