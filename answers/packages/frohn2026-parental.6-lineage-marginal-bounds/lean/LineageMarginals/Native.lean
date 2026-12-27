module

public import LineageMarginals.Marginal

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


def added (N : Network) (x : Configuration) (v : ℕ) :=
  if v = N.root then ∅ else x.states v \ (N.parents v).biUnion x.states

def ind (s : ℕ) (A : Finset ℕ) : ℚ := if s ∈ A then 1 else 0

def projectPPS (N : Network) (S : Finset ℕ) (mu : Marginals) : PPS where
  a v s := avg (factorRegions N) S mu v (fun x => ind s (x.states v))
  change v s := avg (factorRegions N) S mu v (fun x => ind s (added N x v))
  leafChange v := avg (factorRegions N) S mu v (fun x => (charge N x v : ℚ))

lemma charge_added (N : Network) (x : Configuration) (v : ℕ) :
    charge N x v = (added N x v).card := by
  unfold added charge
  split <;> simp

lemma added_sub (N : Network) (x : Configuration) (v : ℕ) :
    added N x v ⊆ x.states v := by
  unfold added
  split
  · exact empty_subset _
  exact sdiff_subset

lemma avg_sum (R : Regions) (S : Finset ℕ) (mu : Marginals) (i : ℕ) (A : Finset ℕ)
    (f : ℕ → Configuration → ℚ) :
    ∑ s ∈ A, avg R S mu i (f s) = avg R S mu i (fun x => ∑ s ∈ A, f s x) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma avg_const (hm : feasible N R S label P mu) (hi : i ∈ R.ids) (k : ℚ) :
    avg R S mu i (fun _ => k) = k := by
  rw [avg,← sum_mul,hm.1 i hi,one_mul]

lemma avg_unit (hm : feasible N R S label P mu) (hi : i ∈ R.ids)
    {f : Configuration → ℚ} (h : ∀ x ∈ support S (R.set i), 0 < mu i x → Unit (f x)) :
    Unit (avg R S mu i f) := by
  exact ⟨(avg_const hm hi 0).symm.le.trans
      (weighted_le hm hi (f:=fun _ => 0) (g:=f) (fun x hx hp => (h x hx hp).1)),
    (weighted_le hm hi (f:=f) (g:=fun _ => 1) (fun x hx hp => (h x hx hp).2)).trans
      (avg_const hm hi 1).le⟩

lemma ind_unit (s : ℕ) (A : Finset ℕ) : Unit (ind s A) := by
  simp [Unit,ind]
  split <;> simp

lemma ind_sum {A : Finset ℕ} (ha : A ⊆ S) : ∑ s ∈ S, ind s A = (A.card : ℚ) := by
  have he : S.filter (· ∈ A) = A :=
    Finset.ext fun x => by rw [mem_filter];exact ⟨And.right,fun hx => ⟨ha hx,hx⟩⟩
  rw [show ∑ s ∈ S, ind s A = ∑ s ∈ S, if s ∈ A then (1:ℚ) else 0 from rfl,
    sum_boole,he]

lemma mass_projection (N : Network) (S : Finset ℕ) (mu : Marginals) (v : ℕ) :
    (projectPPS N S mu).mass S v =
      avg (factorRegions N) S mu v (fun x => ((x.states v).card : ℚ)) := by
  rw [PPS.mass,projectPPS]
  change (∑ s ∈ S, avg (factorRegions N) S mu v (fun x => ind s (x.states v))) = _
  rw [avg_sum (f:=fun s x => ind s (x.states v))]
  exact sum_congr rfl fun x hx => congrArg (mu v x * ·) (ind_sum (states_sub hx v))

lemma change_projection (N : Network) (S : Finset ℕ) (mu : Marginals) (v : ℕ) :
    ∑ s ∈ S, (projectPPS N S mu).change v s =
      avg (factorRegions N) S mu v (fun x => (charge N x v : ℚ)) := by
  change (∑ s ∈ S, avg (factorRegions N) S mu v (fun x => ind s (added N x v))) = _
  rw [avg_sum (f:=fun s x => ind s (added N x v))]
  refine sum_congr rfl fun x hx => congrArg (mu v x * ·) ?_
  exact (ind_sum ((added_sub _ _ _).trans (states_sub hx v))).trans
    (congrArg Nat.cast (charge_added N x v).symm)

lemma factor_valid (hm : feasible N (factorRegions N) S label P mu) (hv : v ∈ N.nodes)
    (hx : x ∈ support S (scope N v)) (hpos : 0 < mu v x) : validNode N label x v :=
  (has_permission hm hv hx hpos).1 _ hv rfl

lemma parent_avg (hm : feasible N (factorRegions N) S label P mu) (hv : v ∈ N.nodes)
    (hu : i ∈ N.parents v) (f : Finset ℕ → ℚ) :
    avg (factorRegions N) S mu i (fun x => f (x.states i)) =
      avg (factorRegions N) S mu v (fun x => f (x.states i)) := by
  have hi := (arc_nodes (parent_iff.mp hu)).1
  rcases lt_trichotomy i v with h|rfl|h
  · exact same_expect hm.2.2 (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hv⟩,h⟩))
      (mem_insert_self _ _) (mem_insert_of_mem hu) f
  · rfl
  exact same_expect hm.2.2 (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hv,hi⟩,h⟩))
    (mem_insert_self _ _) (mem_insert_of_mem hu) f

lemma objective_projection (N : Network) (S : Finset ℕ) (mu : Marginals) :
    (projectPPS N S mu).objective N S = objective N (factorRegions N) S mu := by
  let f (v : ℕ) := avg (factorRegions N) S mu v (fun x => (charge N x v : ℚ))
  have h₀ : f N.root = 0 := by simp [f,avg,charge]
  have h₁ : ∑ v ∈ N.internal.erase N.root, f v = ∑ v ∈ N.internal, f v := by
    apply sum_subset (erase_subset _ _)
    intro i hi hn
    simpa [show i = N.root by simpa [hi] using hn] using h₀
  have h₂ : ∑ v ∈ N.internal, f v + ∑ v ∈ N.leaves, f v = ∑ v ∈ N.nodes, f v :=
    sum_sdiff (filter_subset _ _)
  rw [PPS.objective,sum_congr rfl (fun v _ => change_projection N S mu v)]
  change (∑ v ∈ N.internal.erase N.root, f v) + ∑ v ∈ N.leaves, f v = _
  rw [h₁,h₂,objective]
  refine sum_congr rfl fun i hi => sum_congr rfl fun x _ => ?_
  have he : localCost N (factorRegions N) i x = charge N x i := by
    change i ∈ N.nodes at hi
    have hs : N.nodes.filter (fun v => (factorRegions N).home v = i) = {i} := by
      ext v
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ hi,h⟩⟩
    rw [localCost,hs,sum_singleton]
  rw [he]

end LineageMarginals
