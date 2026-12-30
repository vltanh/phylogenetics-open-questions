module

public import LinkedConcordance.Records
public import LinkedConcordance.Likelihood
public import LinkedConcordance.Absorption

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p k : ℕ}

lemma supported_events {r : Rates m p k} {L : ℝ} {last : Bool}
    {c : Chain (World n m p) n k} (hc : r.matches L last c)
    (u v : World n m p × Pattern n k)
    (hu : u.1.val.traces) (h : c.full u v ≠ 0) : v.1.val.traces := by
  by_cases he : u.1 = v.1
  · exact he ▸ hu
  have hg : r.flow u.1 v.1 ≠ 0 := by
    intro hz
    apply h
    simp [Chain.full, Chain.moves, hc.1, Rates.graph, he, Matrix.one_apply, hz]
  by_contra ht
  apply hg
  unfold Rates.flow
  refine Finset.sum_eq_zero (fun a _ => ite_eq_right fun ha => ?_)
  exact ht (ha.2 ▸ event_records u.1 hu a ha.1)

lemma closed_zero {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (D : V → Prop) (closed : ∀ i j, D i → P i j ≠ 0 → D j)
    (g : V → ℝ) (hg : ∀ i, D i → g i = 0) (b : ℕ) (i : V) (hi : D i) :
    (P ^ b).mulVec g i = 0 := by
  induction b generalizing i with
  | zero => rw [pow_zero, Matrix.one_mulVec, hg _ hi]
  | succ b ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : P i j = 0
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_right _ (ih j (closed i j hi h))

/-- `thm:law` Every locus topology with positive probability is a completed binary forest. -/
theorem topology_support
    (z : Root (World n m p) (Clades n m) n k)
    (root : ∃ r : Rates m p k, ∃ L : ℝ, r.matches L true z.chain)
    (he : z.terminal = terminal) (hm : ∀ u, z.mark u = u.val.recorded)
    (es : List (Epoch (World n m p) n k))
    (valid : ∀ e ∈ es, (∃ r : Rates m p k, ∃ L : ℝ, r.matches L false e.chain) ∧
      (∃ φ, ∀ u, (e.relabel u).val = u.val.relabel φ))
    (u : World n m p) (hu : u.val.traces) (y : Pattern n k) (h : Clades n m)
    (l : Loci m) (ht : ¬LocalTree (h l)) :
    jointLaw z es u y h = 0 := by
  let D (v : World n m p × Pattern n k) := v.1.val.traces
  induction es generalizing u y with
  | nil =>
    obtain ⟨r,L,hc⟩ := root
    let g (v : World n m p × Pattern n k) := z.payoff h v.1 * fair v.2
    have hnn (v) : 0 ≤ g v := mul_nonneg
      (by unfold Root.payoff; split <;> simp) ((fair_mass n k).1 _)
    have hz (v) (hv : D v) : g v = 0 := by
      unfold g Root.payoff
      split
      · rename_i hmatch
        have h' := terminal_tree v.1 hv (he ▸ hmatch.1) l
        rw [← hm, hmatch.2] at h'
        exact False.elim (ht h')
      · exact zero_mul _
    have hs := absorption_series z.chain.full_sub (root_exit z).1 g hnn (u,y)
    exact hs.unique (hasSum_zero.congr_fun (fun j =>
      closed_zero D (supported_events hc) g hz j (u,y) hu))
  | cons e es ih =>
    obtain ⟨⟨r,L,hc⟩,φ,hφ⟩ := valid e List.mem_cons_self
    let g (v : World n m p × Pattern n k) := jointLaw z es (e.relabel v.1) v.2 h
    have hz (v) (hv : D v) : g v = 0 :=
      ih (fun t ht => valid t (List.mem_cons_of_mem _ ht)) (e.relabel v.1)
        (by rw [hφ]; exact boundary_records _ hv _) v.2
    have hs := duration_action e.duration e.chain.full_sub g (u,y)
    exact hs.unique (hasSum_zero.congr_fun (fun j => mul_eq_zero_of_right _
      (closed_zero D (supported_events hc) g hz j (u,y) hu)))

end LinkedConcordance
