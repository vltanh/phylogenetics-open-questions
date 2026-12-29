module

public import LineageMarginals.Marginal

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


lemma scope_charge (hR : R.coversScopes N) (x : Configuration)
    (hv : v ∈ N.nodes) (he : R.home v = i) :
    charge N (x.project (R.set i)) v = charge N x v := by
  apply charge_same
  intro u hu
  rw [← he]
  exact project_state _ ((hR.2.1 _ hv).2 hu)

lemma charge_total (hR : R.coversScopes N) (x : Configuration) :
    ∑ i ∈ R.ids, (localCost N R i (x.project (R.set i)) : ℚ) = (globalCost N x : ℚ) := by
  suffices he : ∑ i ∈ R.ids, localCost N R i (x.project (R.set i)) = globalCost N x by
    exact_mod_cast he
  rw [globalCost,← sum_fiberwise_of_maps_to (g:=R.home) (fun v hv => (hR.2.1 v hv).1)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v hv => ?_
  exact scope_charge hR _ (mem_filter.mp hv).1 (mem_filter.mp hv).2

lemma allowable_restrict (hR : R.coversScopes N) (hx : legal N S label P x)
    (i : ℕ) : localAllowed N label R P i (x.project (R.set i)) := by
  constructor
  · intro v hv he
    apply valid_same _ (hx.2.1 _ hv)
    intro u hu
    rw [← he,project_state _ ((hR.2.1 _ hv).2 hu)]
  intro p hp he
  have h : (x.project (R.set i)).states p.1 = x.states p.1 := by
    by_cases hv : p.1 ∈ N.nodes
    · rw [← he];exact project_state _ ((hR.2.1 _ hv).2 (mem_insert_self _ _))
    ext s
    have he' : (p.1,s) ∉ x :=
      fun h => hv (mem_product.mp (support_iff.mp hx.1 h)).1
    simp [states_iff,proj_iff,he']
  rw [pinOK,h]
  exact hx.2.2 p hp

def atom (R : Regions) (x : Configuration) : Marginals :=
  fun i y => if y = x.project (R.set i) then 1 else 0

lemma atom_overlap {B : Finset ℕ} (hx : x ∈ support S B)
    {I : Finset ℕ} (hi : I ⊆ R.set i) (y : Configuration) :
    restrictMarginal S (R.set i) I (atom R x i) y = if x.project I = y then 1 else 0 := by
  simp only [restrictMarginal,atom,sum_ite_eq',mem_filter,project_support hx,project_twice x hi,
    true_and]

lemma atom_feasible (hR : R.coversScopes N) (hx : legal N S label P x) :
    feasible N R S label P (atom R x) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    simp [atom,project_support hx.1]
  · intro i _ y _
    unfold atom
    split
    next he =>
      subst y
      exact ⟨zero_le_one,fun hn => (hn (allowable_restrict hR hx i)).elim⟩
    exact ⟨le_rfl,fun _ => rfl⟩
  intro e _ _ y _
  rw [atom_overlap hx.1 inter_subset_left,atom_overlap hx.1 inter_subset_right]

lemma atom_value (hR : R.coversScopes N) (hx : x ∈ support S N.nodes) :
    objective N R S (atom R x) = (globalCost N x : ℚ) := by
  rw [objective,← charge_total hR]
  refine sum_congr rfl fun i _ => ?_
  simp [atom,ite_mul,project_support hx]

theorem deterministic_lift (N : Network) (R : Regions) (hR : R.coversScopes N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin)
    (x : Configuration) (hx : legal N S label P x) :
    ∃ mu, feasible N R S label P mu ∧ objective N R S mu = (globalCost N x : ℚ) := by
  exact ⟨_,atom_feasible hR hx,atom_value hR hx.1⟩


end LineageMarginals
