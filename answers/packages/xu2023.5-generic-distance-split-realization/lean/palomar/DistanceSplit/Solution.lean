module

public import DistanceSplit.Recovery
public import DistanceSplit.Witness

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace DistanceSplitChallenge
open DistanceSplit DistanceSplit.Gate
open Finset
open scoped Classical

theorem cut_bound (c : Coloring) (hc : Compatible c) : Left (δ c) ≤ Right (δ c) := by
  exact DistanceSplit.Gate.cut_bound c hc

theorem outside {V S : Type*} [DecidableEq V]
    (N : Forest V S) (h : Valid N) (t : V → Bool) (b : V)
    (hb : ∀ s v, v ≠ N.root → v ≠ b → t (N.parent s v) = t v)
    (s : S) (x v : V) (hx : t x ≠ t b) (hv : t v = t b) :
    v ∉ N.path s x := by
  exact DistanceSplit.Gate.outside N h t b hb s x v hx hv

theorem inside {V S : Type*} [DecidableEq V]
    (N : Forest V S) (h : Valid N) (t : V → Bool) (b : V)
    (hr : t N.root ≠ t b) (hb : ∀ s v, v ≠ N.root → v ≠ b → t (N.parent s v) = t v)
    (s : S) (x v : V) (hx : t x = t b) (hv : t v ≠ t b) :
    v ∈ N.path s x ↔ v ∈ N.path s b := by
  exact DistanceSplit.Gate.inside N h t b hr hb s x v hx hv

theorem switched_cuts {V S : Type*} [DecidableEq V]
    (N : Forest V S) (h : Valid N) (hB : Bridge N) (s : S) (v : V) :
    Compatible (cut N s v) := by
  exact DistanceSplit.Gate.switched_cuts N h hB s v

theorem bridge_bound {V S : Type*} [DecidableEq V]
    [Fintype V] [Fintype S] (N : Forest V S) (h : Valid N)
    (hB : Bridge N) : Left (distance N) ≤ Right (distance N) := by
  exact DistanceSplit.Gate.bridge_bound N h hB

theorem choices :
    (∀ a b c : Bool, ∃ s, pick s = (a,b,c)) ∧
    ∀ s t, pick s = pick t → s = t := by
  exact DistanceSplit.Gate.choices

theorem binary :
    (∀ s v, v ≠ 0 → par s v < v) ∧
    (∀ v, (parents v).length = if v = 0 then 0 else if Hybrid v then 2 else 1) ∧
    (∀ v, (children v).length = if 11 ≤ v then 0 else if Hybrid v then 1 else 2) ∧
    (∀ v, 11 ≤ v ↔ ∃ i, taxon i = v) ∧
    (∀ v, v ≠ 0 → 0 < lengths false v) ∧
    (∀ v, lengths true v = 0 ↔ v = 0 ∨ Hybrid v) := by
  exact DistanceSplit.Gate.binary

theorem level :
    core.Nodup ∧ core.length + 1 = 11 + 3 ∧
    (∀ u v, (u,v) ∈ core ↔ v ≠ 0 ∧ v < 11 ∧ ∃ s, par s v = u) ∧
    (∀ C ∈ cycles, C.Nodup ∧ 3 ≤ C.length ∧
      ∀ e ∈ steps C, e ∈ core ∨ e.swap ∈ core) ∧
    (∀ e ∈ core, ∃ C ∈ cycles, e ∈ steps C ∨ e.swap ∈ steps C) ∧
    (∀ s, path s (taxon 0) = [11,3,1] ∧ path s (taxon 1) = [12,2]) := by
  exact DistanceSplit.Gate.level

theorem valid (zipped : Bool) : Valid (witness zipped) := by
  exact DistanceSplit.Gate.valid zipped

theorem switched_table : ∀ z i j, total z i j = 8 * tab i j := by
  exact DistanceSplit.Gate.switched_table

theorem distance_table (zipped : Bool) : distance (witness zipped) = metric := by
  exact DistanceSplit.Gate.distance_table zipped

theorem strict_table : ∀ x y z w, x ≠ y → z ≠ w → target x = target y →
    target z = target w → target x ≠ target z →
    tab x y + tab z w < tab x z + tab y w ∧
    tab x z + tab y w = tab x w + tab y z := by
  exact DistanceSplit.Gate.strict_table

theorem retained : Retained metric := by
  exact DistanceSplit.Gate.retained

theorem separates : Left metric = 216 ∧ Right metric = 214 := by
  exact DistanceSplit.Gate.separates

theorem counterexample (zipped : Bool) :
    Valid (witness zipped) ∧ Retained (distance (witness zipped)) ∧
    ∀ {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] (N : Forest V S),
      Valid N → Bridge N → distance N ≠ distance (witness zipped) := by
  exact DistanceSplit.Gate.counterexample zipped

theorem separation_radius {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (N : Forest V S) (hv : Valid N) (hb : Bridge N)
    (r : ℝ) (hr : Near (distance N) metric r) : 1 / 11 ≤ r := by
  exact DistanceSplit.Gate.separation_radius N hv hb r hr

theorem five_taxon_separator_table :
    ∀ c : Fin 5 → Bool, ¬ LocalCrossing c 0 → ¬ LocalCrossing c 4 →
      ∀ k : Fin 5, k ≠ 0 → k ≠ 4 →
        (¬ LocalCrossing c k ∨ c 0 ≠ c 4) → ∀ i : Fin 5, ¬ LocalCrossing c i := by
  exact DistanceSplit.five_taxon_separator_table

theorem crossing_face {α : Type*} [DecidableEq α] (c : α → Bool)
    (x : Fin 5 ↪ α) (i : Fin 5) :
    Crossing c (face x i) ↔ LocalCrossing (fun j => c (x j)) i := by
  exact DistanceSplit.crossing_face c x i

theorem closure_preserves_separator {α : Type*} [DecidableEq α]
    (seed : Finset α → Prop) (separated : (Fin 5 ↪ α) → Fin 5 → Prop)
    (c : α → Bool)
    (hseed : ∀ q, seed q → ¬ Crossing c q)
    (hsep : ∀ x k, separated x k → Crossing c (face x k) → c (x 0) ≠ c (x 4))
    {q : Finset α} (h : BClosure seed separated q) : ¬ Crossing c q := by
  exact DistanceSplit.closure_preserves_separator seed separated c hseed hsep h

theorem mean_pair_formula {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i : Fin 3) :
    meanPair w p t top i = commonBase w p t - 2 * internalContribution w t top i := by
  exact DistanceSplit.mean_pair_formula w p t top i

theorem contribution_positive {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∃ s, top s = i) : 0 < internalContribution w t top i := by
  exact DistanceSplit.contribution_positive w t top i hw ht hs

theorem contribution_zero {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hi : ∀ s, top s ≠ i) : internalContribution w t top i = 0 := by
  exact DistanceSplit.contribution_zero w t top i hi

theorem one_topology_four_point {S : Type*} [Fintype S] [Nonempty S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∀ s, top s = i) (hij : i ≠ j) (hik : i ≠ k) :
    meanPair w p t top i < meanPair w p t top j ∧
      meanPair w p t top j = meanPair w p t top k := by
  exact DistanceSplit.one_topology_four_point w p t top i j k hw ht hs hij hik

theorem two_topology_unique_max {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hi : ∃ s, top s = i) (hj : ∃ s, top s = j)
    (hk : ∀ s, top s ≠ k) :
    meanPair w p t top i < meanPair w p t top k ∧
      meanPair w p t top j < meanPair w p t top k := by
  exact DistanceSplit.two_topology_unique_max w p t top i j k hw ht hi hj hk

theorem switching_weight_positive {H : Type*} [Fintype H]
    (g : H → ℝ) (hg₀ : ∀ h, 0 < g h) (hg₁ : ∀ h, g h < 1) (s : H → Bool) :
    0 < switchingWeight g s := by
  exact DistanceSplit.switching_weight_positive g hg₀ hg₁ s

theorem weight_sum {H : Type*} [Fintype H] [DecidableEq H] (g : H → ℝ) :
    ∑ s, switchingWeight g s = 1 := by
  exact DistanceSplit.weight_sum g

theorem switching_weight_boundary {H : Type*} [Fintype H] [DecidableEq H]
    (s t : H → Bool) : switchingWeight (boundary s) t = if t = s then 1 else 0 := by
  exact DistanceSplit.switching_weight_boundary s t

theorem boundary_mean {H : Type*} [Fintype H] [DecidableEq H]
    (s : H → Bool) (f : (H → Bool) → ℝ) :
    (∑ t : H → Bool, switchingWeight (boundary s) t * f t) = f s := by
  exact DistanceSplit.boundary_mean s f

theorem pair_poly_evaluation {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ) (i : Fin 3) :
    MvPolynomial.eval (Sum.elim g l) (pairPoly p t top i) =
      meanPair (switchingWeight g) (pathLength p l) (pathLength t l) top i := by
  exact DistanceSplit.pair_poly_evaluation p t top g l i

theorem difference_at_boundary {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3) :
    MvPolynomial.eval (Sum.elim (boundary s) l) (differencePoly p t top i j) =
      statePair (pathLength p l) (pathLength t l) top s i -
        statePair (pathLength p l) (pathLength t l) top s j := by
  exact DistanceSplit.difference_at_boundary p t top l s i j

theorem difference_poly_nonzero_witness {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3)
    (hij : i ≠ j) (hs : top s = i ∨ top s = j) (ht : 0 < pathLength t l s) :
    differencePoly p t top i j ≠ 0 := by
  exact DistanceSplit.difference_poly_nonzero_witness p t top l s i j hij hs ht

theorem two_topologies_hit_pair : ∀ i j u v : Fin 3, i ≠ j → u ≠ v →
    u = i ∨ u = j ∨ v = i ∨ v = j := by
  exact DistanceSplit.two_topologies_hit_pair

theorem mixed_difference_nonzero {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ s, 0 < pathLength t l s)
    (hm : ∃ u v, top u ≠ top v) (i j : Fin 3) (hij : i ≠ j) :
    differencePoly p t top i j ≠ 0 := by
  exact DistanceSplit.mixed_difference_nonzero p t top l ht hm i j hij

theorem pair_indices_distinct : ∀ k : Fin 3, pairLeft k ≠ pairRight k := by
  exact DistanceSplit.pair_indices_distinct

theorem pair_indices_complete : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
    (i = pairLeft k ∧ j = pairRight k) ∨ (i = pairRight k ∧ j = pairLeft k) := by
  exact DistanceSplit.pair_indices_complete

theorem exception_polynomial_nonzero {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, ∃ u v, top q u ≠ top q v) : exceptionPoly p t top ≠ 0 := by
  exact DistanceSplit.exception_polynomial_nonzero p t top l ht hm

theorem off_exception_pairwise {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ)
    (he : MvPolynomial.eval (Sum.elim g l) (exceptionPoly p t top) ≠ 0)
    (q : Q) (i j : Fin 3) (hij : i ≠ j) :
    meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) i ≠
      meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) j := by
  exact DistanceSplit.off_exception_pairwise p t top g l he q i j hij

theorem eval_specialize {H E : Type*} (l : E → ℝ)
    (p : MvPolynomial (H ⊕ E) ℝ) (g : H → ℝ) :
    MvPolynomial.eval g (specialize l p) = MvPolynomial.eval (Sum.elim g l) p := by
  exact DistanceSplit.eval_specialize l p g

theorem fixed_nonzero {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, Mixed (top q)) :
    specialize l (exceptionPoly p t top) ≠ 0 := by
  exact DistanceSplit.fixed_nonzero p t top l ht hm

theorem radial_finite {α : Type*} (p : MvPolynomial α ℝ) (a x : α → ℝ)
    (ha : MvPolynomial.eval a p ≠ 0) :
    Set.Finite {t : ℝ | MvPolynomial.eval (a + t • x) p = 0} := by
  exact DistanceSplit.radial_finite p a x ha

theorem regular_poly {α : Type*} [Fintype α] (p : MvPolynomial α ℝ) (hp : p ≠ 0) :
    Regular p := by
  exact DistanceSplit.regular_poly p hp

theorem regular_exception {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, Mixed (top q)) :
    Regular (exceptionPoly p t top) ∧ Regular (specialize l (exceptionPoly p t top)) := by
  exact DistanceSplit.regular_exception p t top l ht hm

theorem distinct_pair_sums_reject_four_point (S : Fin 3 → ℝ)
    (hS : ∀ i j, i ≠ j → S i ≠ S j) (i j k : Fin 3) (hjk : j ≠ k) :
    ¬ FourPointAt S i j k := by
  exact DistanceSplit.distinct_pair_sums_reject_four_point S hS i j k hjk

theorem resolved_if_common {T : Type*} [Fintype T] [Nonempty T]
    (w p t : T → ℝ) (q : T → Fin 3) (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (i : Fin 3) (hc : ∀ s, q s = i) :
    Resolved (meanPair w p t q) i := by
  exact DistanceSplit.resolved_if_common w p t q hw ht i hc

theorem common_if_missing {T : Type*} [Fintype T]
    (w p t : T → ℝ) (q : T → Fin 3) (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hm : ∃ m, ∀ s, q s ≠ m)
    (i : Fin 3) (hr : Resolved (meanPair w p t q) i) : ∀ s, q s = i := by
  exact DistanceSplit.common_if_missing w p t q hw ht hm i hr

theorem pointwise_agreement {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (q : (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ s, 0 < pathLength t l s)
    (g : H → ℝ) (h₀ : ∀ i, 0 < g i) (h₁ : ∀ i, g i < 1)
    (hm : ∃ m, ∀ s, q s ≠ m) : Agreement g l p t q := by
  exact DistanceSplit.pointwise_agreement p t q l ht g h₀ h₁ hm

theorem generic_agreement {Q R H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : R → (H → Bool) → E → ℝ) (top : R → (H → Bool) → Fin 3)
    (f : Q → R) (hm : ∀ r, Mixed (top r) → ∃ q, f q = r)
    (g : H → ℝ) (h₀ : ∀ i, 0 < g i) (h₁ : ∀ i, g i < 1)
    (l : E → ℝ) (ht : ∀ r s, 0 < pathLength (t r) l s)
    (he : MvPolynomial.eval g (specialize l (exceptionPoly (p ∘ f) (t ∘ f) (top ∘ f))) ≠ 0)
    (r : R) : Agreement g l (p r) (t r) (top r) := by
  exact DistanceSplit.generic_agreement p t top f hm g h₀ h₁ l ht he r

theorem pair_sum_error (a b A B ε : ℝ) (hε : 0 ≤ ε)
    (ha : |a - A| ≤ ε) (hb : |b - B| ≤ ε) :
    |(a + b) - (A + B)| ≤ 2 * ε := by
  exact DistanceSplit.pair_sum_error a b A B ε hε ha hb

theorem stable_pair_equality {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) :
    |R i - R j| ≤ 4 * ε ↔ S i = S j := by
  exact DistanceSplit.stable_pair_equality S R ε δ hε herr hgap hmargin i j

theorem stable_pair_order {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) (hij : S i < S j) : R i < R j := by
  exact DistanceSplit.stable_pair_order S R ε δ hε herr hgap hmargin i j hij

end DistanceSplitChallenge
