import DisplayedOrder.Main

open DisplayedOrder DisplayedOrder.Tree
open scoped BigOperators
namespace DisplayedOrderChallenge
variable {L K V : Type}

theorem tree_prune_word (f : L → Option K) (b : V → Bool) (t : Tree L V) :
    (word b t).filterMap f = optionWord b (prune f t) := by
  exact DisplayedOrder.Tree.prune_word f b t

theorem tree_complement_word (b : V → Bool) (t : Tree L V) :
    word (fun v => !(b v)) t = (word b t).reverse := by
  exact DisplayedOrder.Tree.complement_word b t

theorem tree_four_shape (z : Tree L V) (h : count z = 4) :
    ∃ (k : Fin 5) (a b c d : L) (r s t : V), z = shape4 k a b c d r s t := by
  exact DisplayedOrder.Tree.four_shape z h

theorem tree_word_eq_iff (t : Tree L V) (hn : (leaves t).Nodup) (f g : V → Bool) :
    word f t = word g t ↔ ∀ v ∈ vertices t, f v = g v := by
  exact DisplayedOrder.Tree.word_eq_iff t hn f g

theorem finite_rotation_table :
    ∀ (k : Fin 5) (a b c d : Taxon4) (r s t : Bool) (q : Q),
    [a,b,c,d].Nodup →
    (allowed q (Tree.word (bits3 r s t) (Tree.shape4 k a b c d 0 1 2)) ↔
      q = base4 k a b c d ∨ Bool.xor s t = decide (q = pairTopology a c)) := by
  exact DisplayedOrder.finite_rotation_table

theorem four_rotation {V : Type} (z : Tree Taxon4 V) (h : Tree.count z = 4)
    (hn : (Tree.leaves z).Nodup) (f : Frame V) (hf : frame4 z = some f)
    (b : V → Bool) (q : Q) :
    allowed q (Tree.word b z) ↔
      q = f.base ∨ Bool.xor (b f.u) (b f.v) = decide (q = f.forbidden) := by
  exact DisplayedOrder.four_rotation z h hn f hf b q

theorem rotation_reduction {L V : Type} (v0 : V) (t : Tree L V)
    (cs : List (Check L)) (hc : ∀ c ∈ cs, Check.valid t c) (b : V → Bool) :
    Admissible t cs b ↔ Meets (generated v0 t cs) b := by
  exact DisplayedOrder.rotation_reduction v0 t cs hc b

theorem anchored_rotation_reduction {L V : Type} (anchor : L) (v0 : V)
    (t : Tree L V) (cs : List (Check L))
    (hc : ∀ c ∈ cs, Check.valid (anchoredTree anchor v0 t) c) (b : V → Bool) :
    (∀ c ∈ cs, allowed c.quartet ((anchoredWord anchor t b).filterMap c.select)) ↔
      Meets (generated v0 (anchoredTree anchor v0 t) cs) b := by
  exact DisplayedOrder.anchored_rotation_reduction anchor v0 t cs hc b

theorem same_circle_iff {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    (f g : V → Bool) :
    SameAnchoredCircle t f g ↔ f = g ∨ f = fun v => !(g v) := by
  exact DisplayedOrder.same_circle_iff t hn cover f g

theorem normalized_circle_injective {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    (es : List (Edge V)) (v0 : V) (f g : NormalSolution es v0)
    (h : SameAnchoredCircle t f.val.val g.val.val) : f = g := by
  exact DisplayedOrder.normalized_circle_injective t hn cover es v0 f g h

theorem count_solutions [Fintype V] (es : List (Edge V)) (f : Solution es) :
    Fintype.card (Solution es) = 2 ^ Fintype.card (Component es) := by
  exact DisplayedOrder.count_solutions es f

theorem count_normalized [Fintype V] (es : List (Edge V)) (v0 : V)
    (f : Solution es) :
    Fintype.card (NormalSolution es v0) = 2 ^ (Fintype.card (Component es) - 1) := by
  exact DisplayedOrder.count_normalized es v0 f

theorem odd_cycle_obstruction (es : List (Edge V)) (u : V)
    (h : SignedWalk es u u true) : ¬ Nonempty (Solution es) := by
  exact DisplayedOrder.odd_cycle_obstruction es u h

theorem quartet_four_sum (q j : Q) (p : Taxon4 → ℝ) (t : ℝ) :
    fourSum (quartetDistance q p t) j = pendantSum p + if q = j then 0 else 2*t := by
  exact DisplayedOrder.quartet_four_sum q j p t

theorem mean_four_sum {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (pendant : I → Taxon4 → ℝ) (j : Q) :
    fourSum (meanDistance w len top pendant) j =
      commonSum w len pendant - 2 * mass w len top j := by
  exact DisplayedOrder.mean_four_sum w len top pendant j

theorem mass_zero_iff {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, 0 < len i) (j : Q) :
    mass w len top j = 0 ↔ ∀ i, top i ≠ j := by
  exact DisplayedOrder.mass_zero_iff w len top hw hl j

theorem maximum_iff_absent {I : Type} [Fintype I] (w len : I → ℝ)
    (top : I → Q) (pendant : I → Taxon4 → ℝ)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, 0 < len i)
    (missing : Q) (hm : ∀ i, top i ≠ missing) (j : Q) :
    MaximumIndex (fourSum (meanDistance w len top pendant)) j ↔
      ∀ i, top i ≠ j := by
  exact DisplayedOrder.maximum_iff_absent w len top pendant hw hl missing hm j

theorem concentrated_violation {I : Type} [Fintype I] [DecidableEq I]
    (w g : I → ℝ) (i0 : I) (M r eta : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hg0 : g i0 ≤ -2) (hgood : ∀ i, i ≠ i0 → g i ≤ 2*M)
    (hM : 0 ≤ M) (hw0 : 1-r*eta ≤ w i0) :
    ∑ i, w i * g i ≤ -2 + 2*(M+1)*r*eta := by
  exact DisplayedOrder.concentrated_violation w g i0 M r eta hw hsum hg0 hgood hM hw0

theorem explicit_violation (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    -2 + 2*(M+1)*r*(1/(4*r*(M+1))) = -(3/2 : ℝ) := by
  exact DisplayedOrder.explicit_violation M r hM hr

theorem bernoulli_survival (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (r : ℕ) :
    1-(r:ℝ)*eta ≤ (1-eta)^r := by
  exact DisplayedOrder.bernoulli_survival eta h0 h1 r

theorem four_sum_error (d observed : Taxon4 → Taxon4 → ℝ) (eta : ℝ)
    (h : ∀ a b, |observed a b - d a b| ≤ eta) (j : Q) :
    |fourSum observed j - fourSum d j| ≤ 2*eta := by
  exact DisplayedOrder.four_sum_error d observed eta h j

theorem robust_absence_test (s observed m : Q → ℝ) (K eta mu tau : ℝ)
    (heta : 0 ≤ eta) (hmu : 0 < mu)
    (hs : ∀ j, s j = K - 2*m j)
    (hm : ∀ j, m j = 0 ∨ mu ≤ m j)
    (hz : ∃ j, m j = 0)
    (herr : ∀ j, |observed j - s j| ≤ 2*eta)
    (htlo : 4*eta ≤ tau) (hthi : tau < 2*mu - 4*eta) (j : Q) :
    (∀ k, observed k - observed j ≤ tau) ↔ m j = 0 := by
  exact DisplayedOrder.robust_absence_test s observed m K eta mu tau heta hmu hs hm hz herr htlo hthi j

end DisplayedOrderChallenge
