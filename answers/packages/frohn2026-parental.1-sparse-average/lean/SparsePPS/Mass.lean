module

public import SparsePPS.Shape

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {N : Network} {x y v u h t : ℕ}

variable {b : Bool} {a : ℕ → Bool → ℚ} {p : ℕ → ℚ}

def mass (a : ℕ → Bool → ℚ) (v : ℕ) := a v false + a v true

def fee (N : Network) (a : ℕ → Bool → ℚ) (s : Bool) (v : ℕ) :=
  positive (a v s - ∑ u ∈ parents N v, a u s)

def charge (N : Network) (a : ℕ → Bool → ℚ) (v : ℕ) :=
  fee N a false v + fee N a true v

def project (a : ℕ → Bool → ℚ) (v : ℕ) := a v true

def penalty (N : Network) (p : ℕ → ℚ) (h : ℕ) :=
  (if observedBelow N h true then positive (1 - ∑ u ∈ parents N h, p u) else 0) +
  (if observedBelow N h false then positive ((∑ u ∈ parents N h, p u) - 1) else 0)

lemma reduced_eq (N : Network) (p : ℕ → ℚ) :
    ReducedCost N p = UpperCost N p + ∑ h ∈ hybrids N, penalty N p h := by
  simp only [ReducedCost, penalty, sum_add_distrib, add_assoc]

lemma fee_nonneg (N : Network) (a : ℕ → Bool → ℚ) (s : Bool) (v : ℕ) : 0 ≤ fee N a s v :=
  le_max_left _ _

lemma project_valid (ha : NativeFeasible N b a) : ReducedFeasible N b (project a) := by
  refine ⟨fun v hv => ha.1 _ (upper_iff.mp hv).1 true, ?_⟩
  intro v _ hl
  simpa [project] using ha.2.1 _ hl true

namespace Valid

variable (hg : Valid N)
include hg

lemma mass_step (ha : NativeFeasible N b a) (he : (u,v) ∈ N.arcs)
    (hd : (parents N v).card = 1) : mass a v ≤ mass a u := by
  have h := ha.2.2.2 _ (hg.ends he).2 (hg.not_root he)
  rw [hg.singleton he hd, sum_singleton] at h
  exact h

lemma mass_one (ha : NativeFeasible N b a) (hv : v ∈ upper N) : mass a v = 1 := by
  have ht := (upper_iff.mp hv).1
  refine le_antisymm ?_ (hg.descend (fun x => 1 ≤ mass a x) ?_ ?_ ht)
  · have hp := (hg.2.2.2.2.1 _ ht).1
    clear ht
    induction hp with
    | refl => exact ha.2.2.1
    | tail _ he ih =>
      exact (hg.mass_step ha he (hg.upper_single hv (hg.not_root he))).trans (ih (hg.above hv he))
  · intro x hx
    unfold mass
    rw [ha.2.1 x hx, ha.2.1 x hx]
    cases N.state x <;> norm_num
  exact fun _ _ he hd h => le_trans h (hg.mass_step ha he hd)

lemma charge_upper (ha : NativeFeasible N b a) (hv : v ∈ upper N) (he : (u,v) ∈ N.arcs) :
    charge N a v = |project a u - project a v| := by
  have h1 := hg.mass_one ha hv
  have h2 := hg.mass_one ha (hg.above hv he)
  unfold mass at h1 h2
  have hd := hg.singleton he (hg.upper_single hv (hg.not_root he))
  simp only [charge, fee, hd, sum_singleton, positive, project]
  rcases le_total (a u true) (a v true) with hh|hh
  · rw [max_eq_left (by linarith : a v false - a u false ≤ 0),
        max_eq_right (by linarith : 0 ≤ a v true - a u true), abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith
  rw [max_eq_right (by linarith : 0 ≤ a v false - a u false),
      max_eq_left (sub_nonpos.mpr hh), abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith

lemma upper_fee (ha : NativeFeasible N b a) :
    UpperCost N (project a) = ∑ v ∈ (upper N).erase N.root, charge N a v := by
  apply sum_bij (fun e _ => e.2)
  · rintro ⟨u,v⟩ he
    obtain ⟨he, _, hv⟩ := mem_filter.mp he
    exact mem_erase.mpr ⟨hg.not_root he, hv⟩
  · rintro ⟨u,v⟩ h ⟨u',v'⟩ h' heq
    change v = v' at heq
    subst v'
    obtain ⟨he, _, hv⟩ := mem_filter.mp h
    have hu := hg.parents_mem (mem_filter.mp h').1
    rw [hg.singleton he (hg.upper_single hv (hg.not_root he)), mem_singleton] at hu
    exact Prod.ext hu.symm rfl
  · intro v hv
    obtain ⟨hn, hv⟩ := mem_erase.mp hv
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [hg.upper_single hv hn]; decide : 0 < (parents N v).card)
    have he := (parents_iff.mp hu).2
    exact ⟨(u,v), mem_filter.mpr ⟨he, hg.above hv he, hv⟩, rfl⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨he, _, hv⟩ := mem_filter.mp h
    exact (hg.charge_upper ha hv he).symm

lemma partition (a : ℕ → Bool → ℚ) :
    NativeCost N a = (∑ v ∈ (upper N).erase N.root, charge N a v) +
      ∑ h ∈ hybrids N, ∑ v ∈ down N h, charge N a v := by
  have hs : N.vertices.erase N.root = (upper N).erase N.root ∪ (hybrids N).biUnion (down N) := by
    ext v
    constructor
    · intro h
      obtain ⟨hn, hv⟩ := mem_erase.mp h
      by_cases hu : v ∈ upper N
      · exact mem_union_left _ (mem_erase.mpr ⟨hn, hu⟩)
      have hh : ¬ ∀ h ∈ hybrids N, ¬ reaches N h v := fun h => hu (upper_iff.mpr ⟨hv,h⟩)
      push Not at hh
      obtain ⟨t, ht, h⟩ := hh
      exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, down_iff.mpr ⟨hv,h⟩⟩)
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨hn, hv⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨hn, (upper_iff.mp hv).1⟩
    obtain ⟨t, ht, hv⟩ := mem_biUnion.mp h
    obtain ⟨hv, hp⟩ := down_iff.mp hv
    exact mem_erase.mpr ⟨fun he => (upper_iff.mp hg.root_upper).2 _ ht (he ▸ hp), hv⟩
  have hd : Disjoint ((upper N).erase N.root) ((hybrids N).biUnion (down N)) := by
    refine disjoint_left.mpr fun v hv hx => ?_
    obtain ⟨t, ht, hp⟩ := mem_biUnion.mp hx
    exact (upper_iff.mp (mem_erase.mp hv).2).2 t ht (down_iff.mp hp).2
  have he : (↑(hybrids N) : Set ℕ).PairwiseDisjoint (down N) := by
    intro h hh t ht hn
    exact disjoint_left.mpr fun v hv gv =>
      hn (hg.unique_hybrid ht hh (down_iff.mp gv).2 (down_iff.mp hv).2)
  change (∑ v ∈ N.vertices.erase N.root, charge N a v) = _
  rw [hs, sum_union hd, sum_biUnion he]

end Valid

end SparsePPS
