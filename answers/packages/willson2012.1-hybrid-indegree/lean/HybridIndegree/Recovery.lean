module

public import HybridIndegree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace HybridIndegree

open Finset

variable {n : ℕ} {N : Network n} {A : ParentLaw N}
variable {w : Vertex n → ℝ} {K : Vertex n → Vertex n → ℝ}

namespace Covariance

variable (C : Covariance N A w K)

include C

/-- Conditioning at a vertex is valid whenever that vertex cannot be an
ancestor of the other argument, irrespective of their topological order. -/
lemma parent_average {u v : Vertex n} (hnot : ¬N.Ancestor v u) :
    K u v = ∑ p ∈ N.parents v, A.probability v p * K u p := by
  suffices h : ∀ u v : Vertex n, ¬N.Ancestor v u →
      K u v = ∑ p ∈ N.parents v, A.probability v p * K u p by
    exact h u v hnot
  intro u
  refine (measure (fun u : Vertex n => u.val)).wf.induction
    (C := fun u => ∀ v, ¬N.Ancestor v u →
      K u v = ∑ p ∈ N.parents v, A.probability v p * K u p) u ?_
  intro u ih v hnot
  by_cases huv : u < v
  · exact C.earlier u v huv
  · have hne : v ≠ u := by
      intro he
      subst v
      exact hnot .refl
    have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) hne
    calc
      K u v = ∑ p ∈ N.parents u, A.probability u p * K v p := by
        rw [C.symmetric u v, C.earlier v u hvu]
      _ = ∑ p ∈ N.parents u, A.probability u p *
          (∑ q ∈ N.parents v, A.probability v q * K q p) := by
        apply Finset.sum_congr rfl
        intro p hp
        congr 1
        rw [C.symmetric v p]
        have hnp : ¬N.Ancestor v p := by
          intro hvp
          exact hnot (hvp.trans (N.ancestor_of_parent hp))
        rw [ih p (N.earlier u p hp) v hnp]
        apply Finset.sum_congr rfl
        intro q hq
        rw [C.symmetric p q]
      _ = ∑ q ∈ N.parents v, A.probability v q *
          (∑ p ∈ N.parents u, A.probability u p * K q p) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ = ∑ q ∈ N.parents v, A.probability v q * K u q := by
        apply Finset.sum_congr rfl
        intro q hq
        congr 1
        rw [← C.earlier q u (lt_trans (N.earlier v q hq) hvu), C.symmetric q u]

lemma normal_parent_average {u v p : Vertex n}
    (hp : N.parents v = {p}) (hnot : ¬N.Ancestor v u) : K u v = K u p := by
  rw [C.parent_average hnot]
  simp [hp, ParentLaw.singleton N A hp]

lemma normal_path_self {a x : Vertex n} (hx : N.NormalPath a x) : K a x = K a a := by
  induction hx with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hab' := N.ancestor_le (N.normalPath_ancestor hab)
    have hbc' : b < c := N.earlier c b (by simp [hbc])
    rw [C.earlier a c (lt_of_le_of_lt hab' hbc')]
    simpa [hbc, ParentLaw.singleton N A hbc] using ih

lemma normal_path_other {a x z : Vertex n} (hx : N.NormalPath a x)
    (hnot : ¬N.Ancestor a z) : K z x = K z a := by
  induction hx with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hac : N.Ancestor a c := N.normalPath_ancestor (.tail hab hbc)
    have hcz : ¬N.Ancestor c z := fun h => hnot (hac.trans h)
    rw [C.normal_parent_average hbc hcz]
    exact ih

lemma normal_paths_cross {a b x y : Vertex n}
    (hx : N.NormalPath a x) (hy : N.NormalPath b y)
    (hab : ¬N.Ancestor a b) (hba : ¬N.Ancestor b a) : K x y = K a b := by
  have hay : ¬N.Ancestor a y := N.normalPath_incomparable hy hab hba
  rw [C.symmetric x y, C.normal_path_other hx hay, C.symmetric y a,
    C.normal_path_other hy hba]

lemma fork {v a b x y : Vertex n} (hab : a ≠ b)
    (ha : N.parents a = {v}) (hb : N.parents b = {v})
    (hx : N.NormalPath a x) (hy : N.NormalPath b y) : K x y = K v v := by
  have hva : v < a := N.earlier a v (by simp [ha])
  have hvb : v < b := N.earlier b v (by simp [hb])
  have hnab : ¬N.Ancestor a b := by
    intro h
    obtain h' | h' := N.ancestor_normal_end hb h
    · exact hab h'
    · exact (not_le_of_gt hva) (N.ancestor_le h')
  have hnba : ¬N.Ancestor b a := by
    intro h
    obtain h' | h' := N.ancestor_normal_end ha h
    · exact hab h'.symm
    · exact (not_le_of_gt hvb) (N.ancestor_le h')
  rw [C.normal_paths_cross hx hy hnab hnba, C.normal_parent_average hb hnba,
    C.symmetric a v, C.normal_path_self (.tail .refl ha)]

lemma root_zero (hw : w 0 = 0) (v : Vertex n) : K 0 v = 0 := by
  refine (measure (fun v : Vertex n => v.val)).wf.induction
    (C := fun v => K 0 v = 0) v ?_
  intro v ih
  by_cases hv : v = 0
  · subst v
    simpa [hw, N.rootParents] using C.diagonal 0
  · have h0v : (0 : Vertex n) < v := by
      have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
      change 0 < v.val
      omega
    rw [C.earlier 0 v h0v]
    apply Finset.sum_eq_zero
    intro p hp
    rw [ih p (N.earlier v p hp), mul_zero]

lemma root_distance (hw : w 0 = 0) (v : Vertex n) : distance K 0 v = K v v := by
  simp [distance, C.root_zero hw]

lemma covariance_from_distance (hw : w 0 = 0) (u v : Vertex n) :
    K u v = (distance K 0 u + distance K 0 v - distance K u v) / 2 := by
  rw [C.root_distance hw u, C.root_distance hw v]
  unfold distance
  ring

lemma normal_weight {p v : Vertex n} (hp : N.parents v = {p}) :
    w v = K v v - K p p := by
  have hdiag := C.diagonal v
  simp only [hp, Finset.sum_singleton, ParentLaw.singleton N A hp, one_mul] at hdiag
  linarith

end Covariance

namespace NormalNetwork

variable (G : NormalNetwork n) (A : ParentLaw G.toNetwork)
variable {w : Vertex n → ℝ} {K : Vertex n → Vertex n → ℝ}

/-- The rooted covariance at a hybrid is a mixture of its parent heights and
observable cross-witness covariances. No restriction on hybrid indegree or
outdegree occurs. -/
lemma hybrid_witness_identity (C : Covariance G.toNetwork A w K)
    {h p : Vertex n} (hh : 2 ≤ (G.parents h).card) (hp : p ∈ G.parents h) :
    K (G.witness p) (G.witness h) = A.probability h p * K p p +
      ∑ q ∈ (G.parents h).erase p,
        A.probability h q * K (G.witness p) (G.witness q) := by
  have hnot : ¬G.toNetwork.Ancestor h (G.witness p) :=
    G.toNetwork.hybrid_not_ancestor_witness hh hp (G.witness_path p)
  rw [C.normal_path_other (G.witness_path h) hnot, C.parent_average hnot]
  rw [← Finset.sum_erase_add _ _ hp]
  have hpdiag : K (G.witness p) p = K p p := by
    rw [C.symmetric, C.normal_path_self (G.witness_path p)]
  rw [hpdiag]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqmem : q ∈ G.parents h := (Finset.mem_erase.mp hq).2
  have hqpAnc := G.noShortcut h q p hqmem hp hqp
  have hpqAnc := G.noShortcut h p q hp hqmem hqp.symm
  have hqxp : ¬G.toNetwork.Ancestor q (G.witness p) :=
    G.toNetwork.normalPath_incomparable (G.witness_path p) hqpAnc hpqAnc
  rw [C.normal_path_other (G.witness_path q) hqxp]

/-- Explicit recovery of a parent height from observed distances when its
inheritance probability is specified and positive. -/
lemma hybrid_parent_recovery (C : Covariance G.toNetwork A w K)
    {h p : Vertex n} (hh : 2 ≤ (G.parents h).card) (hp : p ∈ G.parents h) :
    K p p = (K (G.witness p) (G.witness h) -
      ∑ q ∈ (G.parents h).erase p,
        A.probability h q * K (G.witness p) (G.witness q)) / A.probability h p := by
  have hid := G.hybrid_witness_identity A C hh hp
  have hne : A.probability h p ≠ 0 := ne_of_gt (A.positive h p hp)
  apply (eq_div_iff hne).2
  linarith

/-- Every edge weight of a normal network is identifiable from rooted
average distances when positive inheritance probabilities are specified.
Hybrid indegrees and outdegrees are unrestricted. -/
theorem weights_identifiable
    {w w' : Vertex n → ℝ} {K K' : Vertex n → Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (C : Covariance G.toNetwork A w K) (C' : Covariance G.toNetwork A w' K')
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      distance K x y = distance K' x y) : w = w' := by
  have hkobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed, K x y = K' x y := by
    intro x hx y hy
    rw [C.covariance_from_distance hw.root, C'.covariance_from_distance hw'.root]
    rw [hobs 0 G.rootObserved x hx, hobs 0 G.rootObserved y hy, hobs x hx y hy]
  have hheight : ∀ v, K v v = K' v v := by
    intro v
    refine (measure (fun v : Vertex n => v.val)).wf.induction
      (C := fun v => K v v = K' v v) v ?_
    intro v ih
    by_cases hvobs : v ∈ G.observed
    · exact hkobs v hvobs v hvobs
    · have hv0 : v ≠ 0 := by
        intro he
        subst v
        exact hvobs G.rootObserved
      by_cases hv : (G.parents v).card = 1
      · obtain ⟨a, b, hab, ha, hb⟩ | ⟨h, hvh, hh⟩ :=
          G.normal_fork_or_hybrid_child hv hvobs
        · have hf := C.fork hab ha hb (G.witness_path a) (G.witness_path b)
          have hf' := C'.fork hab ha hb (G.witness_path a) (G.witness_path b)
          rw [← hf, ← hf']
          exact hkobs _ (G.witness_observed a) _ (G.witness_observed b)
        · rw [G.hybrid_parent_recovery A C hh hvh,
            G.hybrid_parent_recovery A C' hh hvh]
          congr 1
          rw [hkobs _ (G.witness_observed v) _ (G.witness_observed h)]
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          rw [hkobs _ (G.witness_observed v) _ (G.witness_observed q)]
      · have hpos : 0 < (G.parents v).card := Finset.card_pos.mpr (G.nonempty v hv0)
        have hh : 2 ≤ (G.parents v).card := by omega
        rw [C.diagonal v, C'.diagonal v, hw.hybrid v hh, hw'.hybrid v hh]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        rw [ih p (G.earlier v p hp)]
  funext v
  by_cases hv0 : v = 0
  · subst v
    rw [hw.root, hw'.root]
  · by_cases hv : (G.parents v).card = 1
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hv
      rw [C.normal_weight hp, C'.normal_weight hp, hheight v, hheight p]
    · have hpos : 0 < (G.parents v).card := Finset.card_pos.mpr (G.nonempty v hv0)
      have hh : 2 ≤ (G.parents v).card := by omega
      rw [hw.hybrid v hh, hw'.hybrid v hh]

end NormalNetwork

end HybridIndegree
