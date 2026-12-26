import TomCompletion.Main

namespace TomCompletionChallenge
open TomCompletion
variable {V : Type*} [SemilatticeInf V]

section OrderStatements

theorem pair_coverage [Fintype V] [OrderBot V] {X : Set V}
    (hb : BreadthTwo (V := V)) (hX : Base X) (v : V) :
    ∃ p : Candidate X, pairVertex p = v := by
  exact TomCompletion.pair_coverage hb hX v

end OrderStatements

section OriginsStatements
variable [Fintype V]

theorem originDistance_eq (h : V → ℝ) (v w : V) :
    originDistance h v w = distance (depth h) v w := by
  exact TomCompletion.originDistance_eq h v w

theorem depth_bot [OrderBot V] (h : V → ℝ) (h0 : h ⊥ = 0) : depth h ⊥ = 0 := by
  exact TomCompletion.depth_bot h h0

theorem depth_rankGap [OrderBot V] {h : V → ℝ} {δ : ℝ}
    (hT : TomOrigins h) (hδ : PositiveGap h δ) : RankGap (depth h) δ := by
  exact TomCompletion.depth_rankGap hT hδ

theorem one_parent_origin (h : V → ℝ) {p v : V} (hp : OneParent p v) :
    h v = depth h v - depth h p := by
  exact TomCompletion.one_parent_origin h hp

theorem two_parent_origin (h : V → ℝ) {p q v : V} (hpq : TwoParents p q v) :
    h v = depth h v - depth h p - depth h q + depth h (p ⊓ q) := by
  exact TomCompletion.two_parent_origin h hpq

end OriginsStatements

section MetricStatements
variable {X : Set V}

theorem common_exact (hb : BreadthTwo (V := V)) (H : V → ℝ) (hm : Monotone H)
    (p q : Candidate X) :
    common (fun a b : X => H (a.val ⊓ b.val)) p q = H (pairVertex p ⊓ pairVertex q) := by
  exact TomCompletion.common_exact hb H hm p q

theorem common_close (hb : BreadthTwo (V := V)) {H : V → ℝ} (hm : Monotone H)
    {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η) (p q : Candidate X) :
    |common G p q - H (pairVertex p ⊓ pairVertex q)| ≤ η := by
  exact TomCompletion.common_close hb hm hG p q

theorem completedDistance_close (hb : BreadthTwo (V := V)) {H : V → ℝ}
    (hm : Monotone H) {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η)
    (p q : Candidate X) :
    |completedDistance G p q - distance H (pairVertex p) (pairVertex q)| ≤ 4 * η := by
  exact TomCompletion.completedDistance_close hb hm hG p q

theorem ancestralSlack_close (hb : BreadthTwo (V := V)) {H : V → ℝ}
    (hm : Monotone H) {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η)
    (p q : Candidate X) :
    |ancestralSlack G p q - 2 * (H (pairVertex p) -
      H (pairVertex p ⊓ pairVertex q))| ≤ 4 * η := by
  exact TomCompletion.ancestralSlack_close hb hm hG p q

theorem overlap_exact [OrderBot V] (H : V → ℝ) (h0 : H ⊥ = 0)
    (root a b : X) (hr : root.val = ⊥) :
    overlap (fun x y : X => distance H x.val y.val) root a b = H (a.val ⊓ b.val) := by
  exact TomCompletion.overlap_exact H h0 root a b hr

theorem overlap_close [OrderBot V] {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) : KernelClose (overlap D root) H (3 * ε / 2) := by
  exact TomCompletion.overlap_close h0 hD root hr

end MetricStatements

section RecoveryStatements
variable {X : Set V}

theorem kernel_reconstruction [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) :
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G η p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G η p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G η p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact TomCompletion.kernel_reconstruction hb hX hη hsep hg hG

end RecoveryStatements

section MainStatements
variable [Fintype V] [OrderBot V] {X : Set V}

theorem tom_reconstruction (hb : BreadthTwo (V := V)) (hX : Base X)
    {h : V → ℝ} (hT : TomOrigins h) {D : X → X → ℝ} {δ ε : ℝ}
    (hδ : PositiveGap h δ) (hε : 0 ≤ ε) (hsep : 6 * ε < δ)
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G (3 * ε / 2) p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G (3 * ε / 2) p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G (3 * ε / 2) p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact TomCompletion.tom_reconstruction hb hX hT hδ hε hsep hD

theorem observed_labels (a : X) : pairVertex (a, a) = a.val := by
  exact TomCompletion.observed_labels a

theorem representative_height_error {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ}
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε)
    (root : X) (hr : root.val = ⊥)
    (rep : V → Candidate X) (hrep : ∀ v, pairVertex (rep v) = v) (v : V) :
    |overlap D root (rep v).1 (rep v).2 - depth h v| ≤ 3 * ε / 2 := by
  exact TomCompletion.representative_height_error hT hD root hr rep hrep v

theorem estimated_height_strictMono {H Hhat : V → ℝ} {δ η : ℝ}
    (hgap : RankGap H δ) (hsep : 2 * η < δ)
    (hH : ∀ v, |Hhat v - H v| ≤ η) : StrictMono Hhat := by
  exact TomCompletion.estimated_height_strictMono hgap hsep hH

theorem maximal_height_parent {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {p v : V} (hpv : p < v)
    (hmax : ∀ u, u < v → Hhat u ≤ Hhat p) : p ⋖ v := by
  exact TomCompletion.maximal_height_parent hstrict hpv hmax

theorem second_parent_selection {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {p q v t : V} (hpq : TwoParents p q v) (ht : t < v) (htp : ¬ t ≤ p)
    (hmax : ∀ u, u < v → ¬ u ≤ p → Hhat u ≤ Hhat t) : t = q := by
  exact TomCompletion.second_parent_selection hstrict hpq ht htp hmax

theorem tom_one_parent_weight_error {h Hhat : V → ℝ} {ε : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ 3 * ε / 2) {p v : V}
    (hp : OneParent p v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p) - h v| ≤ 3 * ε := by
  exact TomCompletion.tom_one_parent_weight_error hH hp hv

theorem tom_two_parent_weight_error {h Hhat : V → ℝ} {ε : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ 3 * ε / 2) {p q v : V}
    (hpq : TwoParents p q v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p - Hhat q + Hhat (p ⊓ q)) - h v| ≤ 6 * ε := by
  exact TomCompletion.tom_two_parent_weight_error hH hpq hv

theorem recovered_positive {w what δ ε : ℝ} (hw : δ ≤ w) (hsep : 6 * ε < δ)
    (he : |what - w| ≤ 6 * ε) : 0 < what := by
  exact TomCompletion.recovered_positive hw hsep he

end MainStatements

end TomCompletionChallenge
