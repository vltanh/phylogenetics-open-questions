module
public import CherryCuts.Paths
public section

namespace CherryCutsChallenge
open CherryCuts Finset
open scoped Classical
variable {L V : Type*}

theorem pendant (C : Finset L → Prop) (S T U : Finset L)
    (binary : forks C) (ne : S.Nonempty)
    (sep : apart C S T) (root : C U) (sub : S ⊆ U)
    (cover : U ⊆ S ∪ T) (out : ¬ T ⊆ U) : C S :=
  CherryCuts.pendant C S T U binary ne sep root sub cover out

theorem heavy (f : Ticket) (h : 4 < total f) :
    (∀ i, ∃ j, f i j = true) ∧ (∃ i, f i 2 = true) ∧
    ∀ i, f i 0 = false → f (!i) 0 = true ∧ f (!i) 2 = true :=
  CherryCuts.heavy f h

theorem detached (D : Overlap L) (cov : D.far ⊆ D.group false ∪ D.group true)
    (i : Bool) (h : ∃ j, D.pay i j = true) : D.C (D.group i ∩ D.far) :=
  CherryCuts.detached D cov i h

theorem paid (D : Overlap L) : total D.pay ≤ 4 :=
  CherryCuts.paid D

theorem glue (k u v a b : ℕ)
    (unmarked : k ≤ 1 + u + v)
    (opt : 1 + u + v ≤ k ∨ a + b ≤ k)
    (merge : a < u+1 → b < v+1 → k ≤ a + b)
    (lu : u ≤ a) (lv : v ≤ b) :
    k = separation u v a b :=
  CherryCuts.glue k u v a b unmarked opt merge lu lv

theorem paired (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1)
    (a b : ℕ) (la : 0 < a) (lb : 0 < b) :
    probe x a b + probe x b a ≤ x :=
  CherryCuts.paired x hx small a b la lb

theorem shared (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1)
    (a b u v : ℕ) (la : 0 < a) (lb : 0 < b) (lu : 0 < u) (lv : 0 < v) :
    probe x a b + probe x b a + x * (probe x u v + probe x v u) ≤ 1 :=
  CherryCuts.shared x hx small a b u v la lb lu lv

theorem coreBound (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1) (c : Core) :
    c.mass x ≤ x :=
  CherryCuts.coreBound x hx small c

theorem overhead (x : ℝ) (hx : 0 ≤ x) (small : 2*x ≤ 1) (p q : Core) :
    (Core.fork p q).mass x ≤ 2*x^2 :=
  CherryCuts.overhead x hx small p q

theorem base : 0 < invBase ∧ 2*invBase ≤ 1 ∧ 2*invBase + 2*invBase^2 = 1 :=
  CherryCuts.base

theorem overlapRate {L : Type*} (D : Overlap L) :
    2*invBase + (total D.pay : ℝ)*invBase^3 +
      (6-(total D.pay : ℝ))*2*invBase^4 ≤ 1 :=
  CherryCuts.overlapRate D

theorem pathRate : 2*invBase + invBase^2 + 2*invBase^3 ≤ 1 :=
  CherryCuts.pathRate

theorem longRate (t : ℕ) (large : 4 ≤ t) : Core.rate invBase t ≤ 1 :=
  CherryCuts.longRate t large

theorem journal :
    let x := (2.846:ℝ)⁻¹
    let y := (2.4634:ℝ)⁻¹
    2*x+x^2+4*x^3 < 1 ∧ 2*y+2*y^3+2*y^4 < 1 ∧ 1+Real.sqrt 3 < 2.846 :=
  CherryCuts.journal

theorem exchange (R : Set V) (c u v : V) (before after : Set V)
    (sharedNode : v ∈ before) (avoid : Disjoint R before) (leaf : c ∉ R)
    (through : u ∈ R → c ∈ R ∨ v ∈ R)
    (path : after ⊆ insert c (insert u before)) :
    Disjoint R after :=
  CherryCuts.exchange R c u v before after sharedNode avoid leaf through path

theorem forceCut (C : Finset L → Prop) (A Y X S E : Finset L)
    (avail : C E) (near : Disjoint A E) (far : Y ⊆ E)
    (a : (A ∩ S).Nonempty) (y : (Y ∩ S).Nonempty)
    (ok : apart C X S) : ¬ crosses X E :=
  CherryCuts.forceCut C A Y X S E avail near far a y ok

theorem distant (a b middle : ℕ) (la : 2 ≤ a) (lb : 2 ≤ b)
    (ne : 0 < middle) : 4 < a+middle+b :=
  CherryCuts.distant a b middle la lb ne

theorem noCherry (p q : ℕ) (short : p ≤ 2) (single : q ≤ p+1)
    (hard : q = 4) : False :=
  CherryCuts.noCherry p q short single hard

theorem multiple (p : ℕ) (h : 2 ≤ p) :
    (p:ℝ)*invBase^(p-1) ≤ 2*invBase :=
  CherryCuts.multiple p h

theorem budget {I : Type*} (s : Finset I) (cost : I → ℝ) (cuts : I → ℕ)
    (work : ℝ) (nw : 0 ≤ work)
    (charge : ∀ i ∈ s, cost i ≤ work * invBase ^ cuts i)
    (rate : ∑ i ∈ s, invBase ^ cuts i ≤ 1) :
    ∑ i ∈ s, cost i ≤ work :=
  CherryCuts.budget s cost cuts work nw charge rate

end CherryCutsChallenge
