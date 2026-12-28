module

public import TomCompletion.Recovery
public import TomCompletion.Origins

@[expose] public section
namespace TomCompletion

/-- Reconstruction by completion of the rooted kernel. -/
theorem tom_reconstruction {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V} (hb : BreadthTwo (V := V)) (hX : Base X)
    {h : V → ℝ} (hT : TomOrigins h) {D : X → X → ℝ} {δ ε : ℝ}
    (hδ : PositiveGap h δ) (hε : 0 ≤ ε) (hsep : 6 * ε < δ)
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G (3 * ε / 2) p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G (3 * ε / 2) p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G (3 * ε / 2) p q ↔ pairVertex p ⋖ pairVertex q) := by
  apply data_reconstruction hb hX (depth_bot h hT.1) hε hsep (depth_rankGap hT hδ)
  intro a b
  simpa only [originDistance_eq] using hD a b

theorem observed_labels {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V} (a : X) : pairVertex (a, a) = a.val := inf_idem a.val

/-- Any representative of each recovered vertex gives the same uniform height bound. -/
theorem representative_height_error {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {X : Set V} {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ}
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε)
    (root : X) (hr : root.val = ⊥)
    (rep : V → Candidate X) (hrep : ∀ v, pairVertex (rep v) = v) (v : V) :
    |overlap D root (rep v).1 (rep v).2 - depth h v| ≤ 3 * ε / 2 := by
  have hclose : DataClose D (depth h) ε := by
    intro a b
    simpa only [originDistance_eq] using hD a b
  have he := overlap_close (depth_bot h hT.1) hclose root hr (rep v).1 (rep v).2
  change |overlap D root (rep v).1 (rep v).2 - depth h (pairVertex (rep v))| ≤ _ at he
  rwa [hrep v] at he

theorem estimated_height_strictMono {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {H Hhat : V → ℝ} {δ η : ℝ}
    (hgap : RankGap H δ) (hsep : 2 * η < δ)
    (hH : ∀ v, |Hhat v - H v| ≤ η) : StrictMono Hhat := by
  intro v w hvw
  have hg := hgap v w hvw
  have hv := abs_le.mp (hH v)
  have hw := abs_le.mp (hH w)
  linarith [hv.1, hv.2, hw.1, hw.2]

/-- A maximum-height strict ancestor is a parent, justifying the efficient scan. -/
theorem maximal_height_parent {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {p v : V} (hpv : p < v)
    (hmax : ∀ u, u < v → Hhat u ≤ Hhat p) : p ⋖ v := by
  refine ⟨hpv, ?_⟩
  intro u hpu huv
  have h := hstrict hpu
  have hm := hmax u huv
  exact (not_lt_of_ge hm) h

theorem second_parent_selection {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {p q v t : V} (hpq : TwoParents p q v) (ht : t < v) (htp : ¬ t ≤ p)
    (hmax : ∀ u, u < v → ¬ u ≤ p → Hhat u ≤ Hhat t) : t = q := by
  have hqp : ¬ q ≤ p := by
    intro h
    rcases hpq.2.2.1.eq_or_eq h hpq.2.1.le with heq | heq
    · exact hpq.1 heq
    · exact hpq.2.1.ne heq
  have htq : t ≤ q := by
    rcases (two_parent_ancestors hpq t).mp ht.le with heq | h | h
    · exact False.elim (ht.ne heq)
    · exact False.elim (htp h)
    · exact h
  by_contra hne
  have hlt := hstrict (lt_of_le_of_ne htq hne)
  exact (not_lt_of_ge (hmax q hpq.2.2.1.lt hqp)) hlt

theorem tom_one_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h Hhat : V → ℝ} {ε : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ 3 * ε / 2) {p v : V}
    (hp : OneParent p v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p) - h v| ≤ 3 * ε := by
  have he := one_parent_weight_error hH hp hv
  linarith

theorem tom_two_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h Hhat : V → ℝ} {ε : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ 3 * ε / 2) {p q v : V}
    (hpq : TwoParents p q v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p - Hhat q + Hhat (p ⊓ q)) - h v| ≤ 6 * ε := by
  have he := two_parent_weight_error hH hpq hv
  linarith

theorem recovered_positive {w what δ ε : ℝ} (hw : δ ≤ w) (hsep : 6 * ε < δ)
    (he : |what - w| ≤ 6 * ε) : 0 < what := by
  have hh := (abs_le.mp he).1
  linarith

end TomCompletion
