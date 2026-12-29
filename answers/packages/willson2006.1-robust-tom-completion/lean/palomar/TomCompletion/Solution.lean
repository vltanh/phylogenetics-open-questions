module

public import TomCompletion.Estimates
public import TomCompletion.Quotient
public import TomCompletion.Size
public import TomCompletion.Endpoint

@[expose] public section
namespace TomCompletionChallenge
open TomCompletion

theorem inf_upper_covers {V : Type*} [SemilatticeInf V] {v p q : V} (hp : v ⋖ p) (hq : v ⋖ q) (hpq : p ≠ q) :
    p ⊓ q = v := by
  exact TomCompletion.inf_upper_covers hp hq hpq

theorem inf_four_choices {V : Type*} [SemilatticeInf V] (hb : BreadthTwo (V := V)) (a b c d : V) :
    ((a ⊓ b) ⊓ c) ⊓ d = a ⊓ b ∨
    ((a ⊓ b) ⊓ c) ⊓ d = a ⊓ c ∨
    ((a ⊓ b) ⊓ c) ⊓ d = a ⊓ d ∨
    ((a ⊓ b) ⊓ c) ⊓ d = b ⊓ c ∨
    ((a ⊓ b) ⊓ c) ⊓ d = b ⊓ d ∨
    ((a ⊓ b) ⊓ c) ⊓ d = c ⊓ d := by
  exact TomCompletion.inf_four_choices hb a b c d

theorem pair_coverage {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V}
    (hb : BreadthTwo (V := V)) (hX : Base X) (v : V) :
    ∃ p : Candidate X, pairVertex p = v := by
  exact TomCompletion.pair_coverage hb hX v

theorem rankGap_mono {V : Type*} [SemilatticeInf V] {H : V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hg : RankGap H δ) :
    Monotone H := by
  exact TomCompletion.rankGap_mono hδ hg

theorem rankGap_strictMono {V : Type*} [SemilatticeInf V] {H : V → ℝ} {δ : ℝ} (hδ : 0 < δ) (hg : RankGap H δ) :
    StrictMono H := by
  exact TomCompletion.rankGap_strictMono hδ hg

theorem originDistance_eq {V : Type*} [SemilatticeInf V] [Fintype V] (h : V → ℝ) (v w : V) :
    originDistance h v w = distance (depth h) v w := by
  exact TomCompletion.originDistance_eq h v w

theorem depth_bot {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] (h : V → ℝ) (h0 : h ⊥ = 0) : depth h ⊥ = 0 := by
  exact TomCompletion.depth_bot h h0

theorem positive_witness {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h : V → ℝ} (hT : TomOrigins h)
    {u v : V} (huv : u < v) : ∃ w, w ≤ v ∧ ¬ w ≤ u ∧ 0 < h w := by
  exact TomCompletion.positive_witness hT huv

theorem depth_rankGap {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h : V → ℝ} {δ : ℝ}
    (hT : TomOrigins h) (hδ : PositiveGap h δ) : RankGap (depth h) δ := by
  exact TomCompletion.depth_rankGap hT hδ

theorem min_close {a b c d η : ℝ} (ha : |a - c| ≤ η) (hb : |b - d| ≤ η) :
    |min a b - min c d| ≤ η := by
  exact TomCompletion.min_close ha hb

theorem minSix_close {a b c d e f a' b' c' d' e' f' η : ℝ}
    (ha : |a-a'| ≤ η) (hb : |b-b'| ≤ η) (hc : |c-c'| ≤ η)
    (hd : |d-d'| ≤ η) (he : |e-e'| ≤ η) (hf : |f-f'| ≤ η) :
    |minSix a b c d e f - minSix a' b' c' d' e' f'| ≤ η := by
  exact TomCompletion.minSix_close ha hb hc hd he hf

theorem minSix_eq {a b c d e f z : ℝ}
    (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c)
    (hd : z ≤ d) (he : z ≤ e) (hf : z ≤ f)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f) :
    minSix a b c d e f = z := by
  exact TomCompletion.minSix_eq ha hb hc hd he hf hz

theorem common_exact {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V)) (H : V → ℝ) (hm : Monotone H)
    (p q : Candidate X) :
    common (fun a b : X => H (a.val ⊓ b.val)) p q = H (pairVertex p ⊓ pairVertex q) := by
  exact TomCompletion.common_exact hb H hm p q

theorem common_close {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V)) {H : V → ℝ} (hm : Monotone H)
    {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η) (p q : Candidate X) :
    |common G p q - H (pairVertex p ⊓ pairVertex q)| ≤ η := by
  exact TomCompletion.common_close hb hm hG p q

theorem completedDistance_close {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V)) {H : V → ℝ}
    (hm : Monotone H) {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η)
    (p q : Candidate X) :
    |completedDistance G p q - distance H (pairVertex p) (pairVertex q)| ≤ 4 * η := by
  exact TomCompletion.completedDistance_close hb hm hG p q

theorem ancestralSlack_close {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V)) {H : V → ℝ}
    (hm : Monotone H) {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η)
    (p q : Candidate X) :
    |ancestralSlack G p q - 2 * (H (pairVertex p) -
      H (pairVertex p ⊓ pairVertex q))| ≤ 4 * η := by
  exact TomCompletion.ancestralSlack_close hb hm hG p q

theorem overlap_exact {V : Type*} [SemilatticeInf V] {X : Set V} [OrderBot V] (H : V → ℝ) (h0 : H ⊥ = 0)
    (root a b : X) (hr : root.val = ⊥) :
    overlap (fun x y : X => distance H x.val y.val) root a b = H (a.val ⊓ b.val) := by
  exact TomCompletion.overlap_exact H h0 root a b hr

theorem overlap_close {V : Type*} [SemilatticeInf V] {X : Set V} [OrderBot V] {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) : KernelClose (overlap D root) H (3 * ε / 2) := by
  exact TomCompletion.overlap_close h0 hD root hr

theorem inf_lt_of_not_le {V : Type*} [SemilatticeInf V] {v w : V} (h : ¬ v ≤ w) : v ⊓ w < v := by
  exact TomCompletion.inf_lt_of_not_le h

theorem ancestorCandidate_correct {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V))
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) (p q : Candidate X) :
    ancestorCandidate G η p q ↔ pairVertex p ≤ pairVertex q := by
  exact TomCompletion.ancestorCandidate_correct hb hη hsep hg hG p q

theorem sameCandidate_correct {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V))
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) (p q : Candidate X) :
    sameCandidate G η p q ↔ pairVertex p = pairVertex q := by
  exact TomCompletion.sameCandidate_correct hb hη hsep hg hG p q

theorem arcCandidate_correct {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) (p q : Candidate X) :
    arcCandidate G η p q ↔ pairVertex p ⋖ pairVertex q := by
  exact TomCompletion.arcCandidate_correct hb hX hη hsep hg hG p q

theorem kernel_reconstruction {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) :
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G η p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G η p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G η p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact TomCompletion.kernel_reconstruction hb hX hη hsep hg hG

theorem data_reconstruction {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} (h0 : H ⊥ = 0) {D : X → X → ℝ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hsep : 6 * ε < δ) (hg : RankGap H δ)
    (hD : DataClose D H ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G (3 * ε / 2) p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G (3 * ε / 2) p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G (3 * ε / 2) p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact TomCompletion.data_reconstruction hb hX h0 hε hsep hg hD

theorem tom_reconstruction {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V} (hb : BreadthTwo (V := V)) (hX : Base X)
    {h : V → ℝ} (hT : TomOrigins h) {D : X → X → ℝ} {δ ε : ℝ}
    (hδ : PositiveGap h δ) (hε : 0 ≤ ε) (hsep : 6 * ε < δ)
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G (3 * ε / 2) p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G (3 * ε / 2) p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G (3 * ε / 2) p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact TomCompletion.tom_reconstruction hb hX hT hδ hε hsep hD

theorem observed_labels {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V} (a : X) : pairVertex (a, a) = a.val := by
  exact TomCompletion.observed_labels a

theorem shared_error {V : Type*} [SemilatticeInf V] {X : Set V} [OrderBot V] {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) (a b x c : X) (hx : x = a ∨ x = b) :
    |overlap D root a b - overlap D root x c -
      (H (a.val ⊓ b.val) - H (x.val ⊓ c.val))| ≤ 2 * ε := by
  exact TomCompletion.shared_error h0 hD root hr a b x c hx

theorem label_test {V : Type*} [SemilatticeInf V] {X : Set V} [OrderBot V] (hb : BreadthTwo (V := V))
    {H : V → ℝ} (h0 : H ⊥ = 0) {D : X → X → ℝ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hsep : 4 * ε < δ) (hg : RankGap H δ)
    (hD : DataClose D H ε) (root : X) (hr : root.val = ⊥)
    (p : Candidate X) (c : X) :
    belowLabel (overlap D root) ε p c ↔ pairVertex p ≤ c.val := by
  exact TomCompletion.label_test hb h0 hε hsep hg hD root hr p c

theorem pair_tests {V : Type*} [SemilatticeInf V] {X : Set V} [OrderBot V] (hb : BreadthTwo (V := V))
    {H : V → ℝ} (h0 : H ⊥ = 0) {D : X → X → ℝ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hsep : 4 * ε < δ) (hg : RankGap H δ)
    (hD : DataClose D H ε) (root : X) (hr : root.val = ⊥)
    (p q : Candidate X) :
    (belowPair (overlap D root) ε p q ↔ pairVertex p ≤ pairVertex q) ∧
    (samePair (overlap D root) ε p q ↔ pairVertex p = pairVertex q) := by
  exact TomCompletion.pair_tests hb h0 hε hsep hg hD root hr p q

theorem tom_sharp_reconstruction {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {h : V → ℝ} (hT : TomOrigins h) {D : X → X → ℝ} {δ ε : ℝ}
    (hδ : PositiveGap h δ) (hε : 0 ≤ ε) (hsep : 4 * ε < δ)
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p c, belowLabel G ε p c ↔ pairVertex p ≤ c.val) ∧
    (∀ p q, samePair G ε p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, belowPair G ε p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, edgePair G ε p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact TomCompletion.tom_sharp_reconstruction hb hX hT hδ hε hsep hD

theorem order_realizations {I V W : Type*} [PartialOrder V] [PartialOrder W]
    (R : I → I → Prop) (f : I → V) (g : I → W)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h₁ : ∀ p q, R p q ↔ f p ≤ f q) (h₂ : ∀ p q, R p q ↔ g p ≤ g q) :
    ∃! e : V ≃o W, ∀ p, e (f p) = g p := by
  exact TomCompletion.order_realizations R f g hf hg h₁ h₂

theorem signature_step {I : Type*} (G : I → I → ℝ) (ε : ℝ)
    (S : Set I) (c : I) (prev next : I × I → ℕ)
    (before : ∀ p q, prev p = prev q ↔ ∀ i ∈ S, belowLabel G ε p i ↔ belowLabel G ε q i)
    (step : ∀ p q, next p = next q ↔ prev p = prev q ∧
      (belowLabel G ε p c ↔ belowLabel G ε q c)) (p q : I × I) :
    next p = next q ↔ ∀ i ∈ insert c S, belowLabel G ε p i ↔ belowLabel G ε q i := by
  exact TomCompletion.signature_step G ε S c prev next before step p q

theorem signature_complete {I : Type*} (G : I → I → ℝ) (ε : ℝ)
    (code : I × I → ℕ) (h : ∀ p q, code p = code q ↔
      ∀ i ∈ Set.univ, belowLabel G ε p i ↔ belowLabel G ε q i) (p q : I × I) :
    code p = code q ↔ samePair G ε p q := by
  exact TomCompletion.signature_complete G ε code h p q

theorem estimated_height_strictMono {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {H Hhat : V → ℝ} {δ η : ℝ}
    (hgap : RankGap H δ) (hsep : 2 * η < δ)
    (hH : ∀ v, |Hhat v - H v| ≤ η) : StrictMono Hhat := by
  exact TomCompletion.estimated_height_strictMono hgap hsep hH

theorem maximal_height_parent {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {p v : V} (hpv : p < v)
    (hmax : ∀ u, u < v → Hhat u ≤ Hhat p) : p ⋖ v := by
  exact TomCompletion.maximal_height_parent hstrict hpv hmax

theorem second_parent_selection {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {p q v t : V} (hpq : TwoParents p q v) (ht : t < v) (htp : ¬ t ≤ p)
    (hmax : ∀ u, u < v → ¬ u ≤ p → Hhat u ≤ Hhat t) : t = q := by
  exact TomCompletion.second_parent_selection hstrict hpq ht htp hmax

theorem parent_label {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {p v : V} (hp : p ⋖ v) : ∃ c : X, v ⊓ c.val = p := by
  exact TomCompletion.parent_label hb hX hp

theorem parent_on_list {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {p : V} {a b : X} (hp : p ⋖ a.val ⊓ b.val) :
    onList a b p := by
  exact TomCompletion.parent_on_list hb hX hp

theorem list_maximum {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {a b : X} {p : V} (hp : onList a b p)
    (hmax : ∀ u, onList a b u → Hhat u ≤ Hhat p) : p ⋖ a.val ⊓ b.val := by
  exact TomCompletion.list_maximum hb hX hstrict hp hmax

theorem list_second {V : Type*} [SemilatticeInf V] {X : Set V} [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {a b : X} {p q t : V} (hpq : TwoParents p q (a.val ⊓ b.val))
    (ht : onList a b t) (htp : ¬ t ≤ p)
    (hmax : ∀ u, onList a b u → ¬ u ≤ p → Hhat u ≤ Hhat t) : t = q := by
  exact TomCompletion.list_second hb hX hstrict hpq ht htp hmax

theorem one_parent_ancestors {V : Type*} [SemilatticeInf V] [Fintype V] {p v : V} (hp : OneParent p v) (u : V) :
    u ≤ v ↔ u = v ∨ u ≤ p := by
  exact TomCompletion.one_parent_ancestors hp u

theorem two_parent_ancestors {V : Type*} [SemilatticeInf V] [Fintype V] {p q v : V} (hpq : TwoParents p q v) (u : V) :
    u ≤ v ↔ u = v ∨ u ≤ p ∨ u ≤ q := by
  exact TomCompletion.two_parent_ancestors hpq u

theorem sum_indicator {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableEq V] (v : V) (a : ℝ) : (∑ u, if u = v then a else 0) = a := by
  exact TomCompletion.sum_indicator v a

theorem one_parent_origin {V : Type*} [SemilatticeInf V] [Fintype V] (h : V → ℝ) {p v : V} (hp : OneParent p v) :
    h v = depth h v - depth h p := by
  exact TomCompletion.one_parent_origin h hp

theorem two_parent_origin {V : Type*} [SemilatticeInf V] [Fintype V] (h : V → ℝ) {p q v : V} (hpq : TwoParents p q v) :
    h v = depth h v - depth h p - depth h q + depth h (p ⊓ q) := by
  exact TomCompletion.two_parent_origin h hpq

theorem representative_height_error {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V} {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ}
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε)
    (root : X) (hr : root.val = ⊥)
    (rep : V → Candidate X) (hrep : ∀ v, pairVertex (rep v) = v) (v : V) :
    |overlap D root (rep v).1 (rep v).2 - depth h v| ≤ 3 * ε / 2 := by
  exact TomCompletion.representative_height_error hT hD root hr rep hrep v

theorem clipped_error {x y e : ℝ} (hy : 0 ≤ y) (he : |x-y| ≤ e) :
    |clipped x - y| ≤ e := by
  exact TomCompletion.clipped_error hy he

theorem one_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] {h Hhat : V → ℝ} {η : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ η) {p v : V}
    (hp : OneParent p v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p) - h v| ≤ 2 * η := by
  exact TomCompletion.one_parent_weight_error hH hp hv

theorem two_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] {h Hhat : V → ℝ} {η : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ η) {p q v : V}
    (hpq : TwoParents p q v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p - Hhat q + Hhat (p ⊓ q)) - h v| ≤ 4 * η := by
  exact TomCompletion.two_parent_weight_error hH hpq hv

theorem tom_one_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h Hhat : V → ℝ} {ε : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ 3 * ε / 2) {p v : V}
    (hp : OneParent p v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p) - h v| ≤ 3 * ε := by
  exact TomCompletion.tom_one_parent_weight_error hH hp hv

theorem tom_two_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h Hhat : V → ℝ} {ε : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ 3 * ε / 2) {p q v : V}
    (hpq : TwoParents p q v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p - Hhat q + Hhat (p ⊓ q)) - h v| ≤ 6 * ε := by
  exact TomCompletion.tom_two_parent_weight_error hH hpq hv

theorem recovered_positive {w what δ ε : ℝ} (hw : δ ≤ w) (hsep : 6 * ε < δ)
    (he : |what - w| ≤ 6 * ε) : 0 < what := by
  exact TomCompletion.recovered_positive hw hsep he

theorem witness_meet {V : Type*} [SemilatticeInf V] {X : Set V} {a b x c : X} (hx : x = a ∨ x = b)
    (hp : x.val ⊓ c.val ≤ a.val ⊓ b.val) :
    (a.val ⊓ b.val) ⊓ c.val = x.val ⊓ c.val := by
  exact TomCompletion.witness_meet hx hp

theorem witness_intersection {V : Type*} [SemilatticeInf V] {X : Set V} (hb : BreadthTwo (V := V))
    {a b x y c d : X} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hpq : TwoParents (x.val ⊓ c.val) (y.val ⊓ d.val) (a.val ⊓ b.val)) :
    (x.val ⊓ c.val) ⊓ (y.val ⊓ d.val) = c.val ⊓ d.val := by
  exact TomCompletion.witness_intersection hb hx hy hpq

theorem hybrid_error {V : Type*} [SemilatticeInf V] [OrderBot V] {X : Set V} {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) (a b x y c d : X)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) :
    let G := overlap D root
    |G a b - G x c - G y d + G c d -
      (H (a.val ⊓ b.val) - H (x.val ⊓ c.val) - H (y.val ⊓ d.val) +
        H (c.val ⊓ d.val))| ≤ 3 * ε := by
  exact TomCompletion.hybrid_error h0 hD root hr a b x y c d hx hy

theorem regular_estimate {V : Type*} [SemilatticeInf V] [OrderBot V] {X : Set V} [Fintype V] {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D (depth h) ε)
    (root : X) (hr : root.val = ⊥) (a b x c : X) (hx : x = a ∨ x = b)
    (hp : OneParent (x.val ⊓ c.val) (a.val ⊓ b.val)) :
    let G := overlap D root
    |clipped (G a b - G x c) - h (a.val ⊓ b.val)| ≤ 2 * ε := by
  exact TomCompletion.regular_estimate hT hD root hr a b x c hx hp

theorem hybrid_estimate {V : Type*} [SemilatticeInf V] [OrderBot V] {X : Set V} [Fintype V] (hb : BreadthTwo (V := V))
    {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D (depth h) ε)
    (root : X) (hr : root.val = ⊥) (a b x y c d : X)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hpq : TwoParents (x.val ⊓ c.val) (y.val ⊓ d.val) (a.val ⊓ b.val)) :
    let G := overlap D root
    |clipped (G a b - G x c - G y d + G c d) - h (a.val ⊓ b.val)| ≤ 3 * ε := by
  exact TomCompletion.hybrid_estimate hb hT hD root hr a b x y c d hx hy hpq

theorem weight_positive {w what δ ε : ℝ} (hw : δ ≤ w) (hsep : 3 * ε < δ)
    (he : |what - w| ≤ 3 * ε) : 0 < what := by
  exact TomCompletion.weight_positive hw hsep he

theorem support_test {w what δ ε : ℝ} (hw : w = 0 ∨ δ ≤ w) (hsep : 6 * ε < δ)
    (he : |what - w| ≤ 3 * ε) : 3 * ε < what ↔ 0 < w := by
  exact TomCompletion.support_test hw hsep he

theorem scale_distance {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableLE V] (h : V → ℕ) (t : ℝ) (v w : V) :
    originDistance (scaleOrigin h t) v w = natDistance h v w * t := by
  exact TomCompletion.scale_distance h t v w

theorem scale_depth {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableLE V] (h : V → ℕ) (t : ℝ) (v : V) :
    depth (scaleOrigin h t) v = natDepth h v * t := by
  exact TomCompletion.scale_depth h t v

theorem scale_fit {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableLE V] [OrderBot V] {I : Type*} {α : I → V} {r : I}
    {h : V → ℕ} {m : ℕ} {D : I → I → ℕ} {t : ℝ}
    (ht : 0 < t) (hi : Function.Injective α) (hr : α r = ⊥)
    (hx : Base (Set.range α)) (hb : BreadthTwo (V := V))
    (hg : natGap h m) (hd : closeNat α h D) : fits α r h m D t := by
  exact TomCompletion.scale_fit ht hi hr hx hb hg hd

theorem endpoint_models {t : ℝ} (ht : 0 < t) :
    fits Star.label .r Star.origins 4 treeData t ∧
    fits Refined.label .r Refined.origins 4 treeData t ∧
    (Star.a ⊓ Star.b ≤ Star.c) ∧ ¬ (Refined.a ⊓ Refined.b ≤ Refined.c) ∧
    Fintype.card Star < Fintype.card Refined := by
  exact TomCompletion.endpoint_models ht

theorem topology_obstruction {t : ℝ} (ht : 0 < t)
    (f : (Tripod → Tripod → ℝ) → ℕ) :
    let D := fun first second => treeData first second * t
    fits Star.label .r Star.origins 4 treeData t ∧
    fits Refined.label .r Refined.origins 4 treeData t ∧
    (f D ≠ Fintype.card Star ∨ f D ≠ Fintype.card Refined) := by
  exact TomCompletion.topology_obstruction ht f

theorem weight_models {t : ℝ} (ht : 0 < t) :
    fits Reticulate.label .r Reticulate.origins 6 networkData t ∧
    fits Reticulate.label .r Reticulate.alternate 6 networkData t ∧
    OneParent Reticulate.v Reticulate.t ∧
    TwoParents Reticulate.p Reticulate.q Reticulate.v ∧
    Reticulate.j ⊓ Reticulate.u = Reticulate.t ∧
    Reticulate.k ⊓ Reticulate.u = Reticulate.v := by
  exact TomCompletion.weight_models ht

theorem weight_values (t : ℝ) :
    scaleOrigin Reticulate.origins t Reticulate.v = 0 ∧
    scaleOrigin Reticulate.alternate t Reticulate.v = 6 * t ∧
    scaleOrigin Reticulate.origins t Reticulate.t -
      scaleOrigin Reticulate.alternate t Reticulate.t = 4 * t ∧
    depth (scaleOrigin Reticulate.origins t) Reticulate.t -
      depth (scaleOrigin Reticulate.alternate t) Reticulate.t = 3 * t := by
  exact TomCompletion.weight_values t

theorem two_point_error {x y e : ℝ} (h : x - y = 2 * e) (z : ℝ) :
    e ≤ |z - x| ∨ e ≤ |z - y| := by
  exact TomCompletion.two_point_error h z

theorem weight_obstruction {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    let h := scaleOrigin Reticulate.origins t
    let h' := scaleOrigin Reticulate.alternate t
    fits Reticulate.label .r Reticulate.origins 6 networkData t ∧
    fits Reticulate.label .r Reticulate.alternate 6 networkData t ∧
    (h Reticulate.v = 0 ∧ 0 < h' Reticulate.v) ∧
    (3 * t ≤ |a - h Reticulate.v| ∨ 3 * t ≤ |a - h' Reticulate.v|) ∧
    (2 * t ≤ |b - h Reticulate.t| ∨ 2 * t ≤ |b - h' Reticulate.t|) ∧
    (3 * t / 2 ≤ |c - depth h Reticulate.t| ∨ 3 * t / 2 ≤ |c - depth h' Reticulate.t|) := by
  exact TomCompletion.weight_obstruction ht a b c

theorem vertex_bound {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V]
    {X : Set V} [Fintype X] (hb : BreadthTwo (V := V)) (hx : Base X) :
    Fintype.card V ≤ (Fintype.card X).choose 2 + 1 := by
  exact TomCompletion.vertex_bound hb hx

theorem segment_eq {n : ℕ} {x y : Segment n} : x = y ↔ x.lo = y.lo ∧ x.hi = y.hi := by
  exact TomCompletion.segment_eq

theorem extremes_bijective (n : ℕ) : Function.Bijective (extremes (n := n)) := by
  exact TomCompletion.extremes_bijective n

theorem endpoint_injective (n : ℕ) : Function.Injective (endpoint (n := n)) := by
  exact TomCompletion.endpoint_injective n

theorem hull_size (n : ℕ) :
    Fintype.card (Hull n) = (n + 1).choose 2 + 1 ∧
    Fintype.card (Set.range (endpoint (n := n))) = n + 1 := by
  exact TomCompletion.hull_size n

theorem segment_breadth (n : ℕ) : BreadthTwo (V := Segment n) := by
  exact TomCompletion.segment_breadth n

theorem hull_breadth (n : ℕ) : BreadthTwo (V := Hull n) := by
  exact TomCompletion.hull_breadth n

theorem segment_order {n : ℕ} {x y : Segment n} : x ≤ y ↔ x.lo ≤ y.lo ∧ y.hi ≤ x.hi := by
  exact TomCompletion.segment_order

theorem segment_cover {n : ℕ} {x y : Segment n} :
    x ⋖ y ↔ (x.lo + 1 = y.lo ∧ x.hi = y.hi) ∨ (x.lo = y.lo ∧ x.hi = y.hi + 1) := by
  exact TomCompletion.segment_cover

theorem hull_base (n : ℕ) : Base (Set.range (endpoint (n := n))) := by
  exact TomCompletion.hull_base n

theorem hull_root_parent {n : ℕ} {x : Segment n} :
    (⊥ : Hull n) ⋖ (x : Hull n) ↔ x.lo = 0 ∧ x.hi + 1 = n := by
  exact TomCompletion.hull_root_parent

theorem hull_parent {n : ℕ} {x : Segment n} {y : Hull n} :
    y ⋖ (x : Hull n) ↔
    (y = ⊥ ∧ x.lo = 0 ∧ x.hi + 1 = n) ∨
    (∃ z : Segment n, y = ↑z ∧ z.lo + 1 = x.lo ∧ z.hi = x.hi) ∨
    (∃ z : Segment n, y = ↑z ∧ z.lo = x.lo ∧ z.hi = x.hi + 1) := by
  exact TomCompletion.hull_parent

theorem hull_tom (n : ℕ) : TomOrigins (unitWeight (n := n)) ∧
    PositiveGap (unitWeight (n := n)) 1 := by
  exact TomCompletion.hull_tom n

theorem sharp_size (n : ℕ) :
    BreadthTwo (V := Hull n) ∧ Base (Set.range (endpoint (n := n))) ∧
    TomOrigins (unitWeight (n := n)) ∧ PositiveGap (unitWeight (n := n)) 1 ∧
    Fintype.card (Set.range (endpoint (n := n))) = n + 1 ∧
    Fintype.card (Hull n) = (n + 1).choose 2 + 1 := by
  exact TomCompletion.sharp_size n

theorem linear_bound_counterexample :
    BreadthTwo (V := Hull 6) ∧ Base (Set.range (endpoint (n := 6))) ∧
    TomOrigins (unitWeight (n := 6)) ∧
    3 * Fintype.card (Set.range (endpoint (n := 6))) - 2 < Fintype.card (Hull 6) := by
  exact TomCompletion.linear_bound_counterexample

end TomCompletionChallenge
