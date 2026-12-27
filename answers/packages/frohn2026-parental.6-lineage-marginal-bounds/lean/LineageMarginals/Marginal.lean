module

public import LineageMarginals.Basic

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


def avg (R : Regions) (S : Finset ℕ) (mu : Marginals) (i : ℕ)
    (f : Configuration → ℚ) : ℚ := ∑ x ∈ support S (R.set i), mu i x * f x

lemma push_weight (S B I : Finset ℕ) (w : Configuration → ℚ) (f : Configuration → ℚ) :
    ∑ y ∈ support S I, restrictMarginal S B I w y * f y =
      ∑ x ∈ support S B, w x * f (x.project I) := by
  have hr (x) (hx : x ∈ support S B) : x.project I ∈ support S I :=
    project_support hx I
  rw [← sum_fiberwise_of_maps_to (g:=fun x => x.project I) hr (fun x => w x * f (x.project I))]
  refine sum_congr rfl fun y _ => ?_
  rw [restrictMarginal,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma link_expect (h : consistent R S mu) (he : (i,j) ∈ R.links) (f : Configuration → ℚ) :
    avg R S mu i (fun x => f (x.project (R.set i ∩ R.set j))) =
      avg R S mu j (fun x => f (x.project (R.set i ∩ R.set j))) := by
  rw [avg,avg,← push_weight,← push_weight]
  exact sum_congr rfl fun y hy => congrArg (· * f y) (h _ he y hy)

lemma same_expect (h : consistent R S mu) (he : (i,j) ∈ R.links ∨ (j,i) ∈ R.links)
    (hi : v ∈ R.set i) (hj : v ∈ R.set j) (f : Finset ℕ → ℚ) :
    avg R S mu i (fun x => f (x.states v)) = avg R S mu j (fun x => f (x.states v)) := by
  rcases he with he|he
  · simpa only [project_state _ (mem_inter.mpr ⟨hi,hj⟩)]
      using link_expect h he (fun x => f (x.states v))
  simpa only [project_state _ (mem_inter.mpr ⟨hj,hi⟩)]
    using (link_expect h he (fun x => f (x.states v))).symm

lemma shared_node (hr : runningIntersection N R) (hm : consistent R S mu)
    (hv : v ∈ N.nodes) (hi : i ∈ R.ids) (hj : j ∈ R.ids)
    (hvi : v ∈ R.set i) (hvj : v ∈ R.set j) (f : Finset ℕ → ℚ) :
    avg R S mu i (fun x => f (x.states v)) = avg R S mu j (fun x => f (x.states v)) := by
  have ht := hr v hv i hi j hj hvi hvj
  clear hvj hj
  induction ht with
  | refl => rfl
  | tail _ h ih => exact ih.trans (same_expect hm h.2.2 h.1 h.2.1 f)

lemma positive_support (hm : feasible N R S label P mu) (hi : i ∈ R.ids)
    (f : Configuration → ℚ) (hn : ∀ x, 0 ≤ f x)
    (he : avg R S mu i f = 0) (hx : x ∈ support S (R.set i)) (hpos : 0 < mu i x) :
    f x = 0 := by
  by_contra h
  exact he.not_gt (sum_pos'
    (fun y hy => mul_nonneg (hm.2.1 _ hi y hy).1 (hn y))
    ⟨x,hx,mul_pos hpos (lt_of_le_of_ne (hn x) (Ne.symm h))⟩)

theorem home_pin_general (N : Network) (R : Regions) (hR : R.coversScopes N)
    (hr : runningIntersection N R) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (mu : Marginals) (hm : feasible N R S label P mu)
    (p : Pin) (hp : p ∈ P) (i : ℕ) (hi : i ∈ R.ids) (hv : p.1 ∈ R.set i) :
    ∀ x ∈ support S (R.set i), ¬pinOK x p → mu i x = 0 := by
  classical
  have hn := hR.1 i hi hv
  obtain ⟨hi',hs⟩ := hR.2.1 _ hn
  let f : Finset ℕ → ℚ := fun t => if (p.2.1 ∈ t ↔ p.2.2 = true) then 0 else 1
  have h₀ : avg R S mu i (fun y => f (y.states p.1)) = 0 := by
    rw [shared_node hr hm.2.2 hn hi hi' hv (hs (mem_insert_self _ _)) f]
    apply sum_eq_zero
    intro y hy
    rcases (hm.2.1 _ hi' _ hy).1.eq_or_lt with h|h
    · rw [← h,zero_mul]
    have hok := (has_permission hm hi' hy h).2 p hp rfl
    change mu _ y * f (y.states p.1) = 0
    rw [show f (y.states p.1) = 0 from ite_eq_left hok,mul_zero]
  intro x hx hbad
  refine le_antisymm (le_of_not_gt fun h => ?_) (hm.2.1 _ hi _ hx).1
  have hz := positive_support hm hi _ (fun _ => by unfold f;split <;> norm_num) h₀ hx h
  exact one_ne_zero ((show (1:ℚ) = f (x.states p.1) from (ite_eq_right hbad).symm).trans hz)

theorem home_pin_propagates (N : Network) (_hN : N.TreeChild) (J : Junction) (hJ : J.valid N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin) (mu : Marginals)
    (hm : feasible N J.region S label P mu) (p : Pin) (hp : p ∈ P)
    (i : ℕ) (hi : i ∈ J.region.ids) (hv : p.1 ∈ J.region.set i) :
    ∀ x ∈ support S (J.region.set i), ¬pinOK x p → mu i x = 0 := by
  exact home_pin_general N J.region hJ.1 hJ.2.1 S label P mu hm p hp i hi hv


end LineageMarginals
