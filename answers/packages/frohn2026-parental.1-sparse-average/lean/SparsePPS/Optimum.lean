module

public import SparsePPS.Rounding

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {N : Network} {x y v u h t : ℕ}

variable {b : Bool} {a : ℕ → Bool → ℚ} {p : ℕ → ℚ}

def onUpper (N : Network) (q : upper N → ℚ) (v : ℕ) : ℚ :=
  if hv : v ∈ upper N then q ⟨v,hv⟩ else 0

lemma restrict_upper (N : Network) (q : ℕ → ℚ) (hv : v ∈ upper N) :
    onUpper N (fun x => q x.val) v = q v := by simp [onUpper, hv]

lemma unrestrict (N : Network) (q : upper N → ℚ) (hv : v ∈ upper N) :
    onUpper N q v = q ⟨v,hv⟩ := by simp [onUpper, hv]

theorem half_integral_optimum (N : Network) (hN : Valid N) :
    ∃ p, ReducedFeasible N false p ∧
      (∀ v ∈ upper N, p v = 0 ∨ p v = (1/2 : ℚ) ∨ p v = 1) ∧
      (∀ q, ReducedFeasible N false q → ReducedCost N p ≤ ReducedCost N q) := by
  let available := Fintype.piFinset (fun _ : upper N => ({0,1/2,1} : Finset ℚ))
  let choices := available.filter (fun q => ReducedFeasible N false (onUpper N q))
  have insert_valid (q : ℕ → ℚ) (hq : ReducedFeasible N false q)
      (hv : ∀ v ∈ upper N, q v = 0 ∨ q v = (1/2 : ℚ) ∨ q v = 1) :
      (fun x : upper N => q x.val) ∈ choices := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro x
      simpa only [mem_insert, mem_singleton] using hv _ x.property
    constructor
    · intro v hu
      rw [restrict_upper N q hu]
      exact hq.1 v hu
    intro v hu hl
    rw [restrict_upper N q hu]
    exact hq.2 _ hu hl
  have hn : choices.Nonempty := by
    let q := fun v => if N.state v then (1 : ℚ) else 0
    refine ⟨_, insert_valid q ⟨?_, fun v _ _ => rfl⟩ ?_⟩
    · intro v _
      unfold q
      split <;> norm_num
    intro v _
    unfold q
    split <;> simp
  obtain ⟨x, hx, hmin⟩ := choices.exists_min_image (fun y => ReducedCost N (onUpper N y)) hn
  refine ⟨_, (mem_filter.mp hx).2, ?_, ?_⟩
  · intro v hu
    rw [unrestrict N x hu]
    have hm := Fintype.mem_piFinset.mp (mem_filter.mp hx).1 ⟨v,hu⟩
    simpa only [mem_insert, mem_singleton] using hm
  intro q hq
  obtain ⟨r, hr, hh, hle⟩ := Round.round_le hN hq
  refine (hmin _ (insert_valid r hr hh)).trans ?_
  rwa [hN.cost_congr (fun v hv => restrict_upper N r hv)]

lemma penalty_bounds (hg : Valid N) (hp : ReducedFeasible N b p) (hh : h ∈ hybrids N) :
    0 ≤ penalty N p h ∧ penalty N p h ≤ 1 := by
  have hn : 0 ≤ ∑ u ∈ parents N h, p u :=
    sum_nonneg fun _ hu => (hp.1 _ (hg.above_hybrid hh (parents_iff.mp hu).2)).1
  have hb : (∑ u ∈ parents N h, p u) ≤ 2 := by
    refine (sum_le_sum (s := parents N h) fun u hu =>
      (hp.1 _ (hg.above_hybrid hh (parents_iff.mp hu).2)).2.1).trans_eq ?_
    simp [(hybrid_iff.mp hh).2]
  unfold penalty positive
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma between (hg : Valid N) (hp : ReducedFeasible N b p) :
    UpperCost N p ≤ ReducedCost N p ∧
      ReducedCost N p ≤ UpperCost N p + ((hybrids N).card : ℚ) := by
  rw [reduced_eq]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun _ hh => (penalty_bounds hg hp hh).1)
  refine add_le_add le_rfl ((sum_le_sum fun _ hh => (penalty_bounds hg hp hh).2).trans_eq ?_)
  simp

theorem additive_bound (N : Network) (hN : Valid N) (f l i : ℚ)
    (hF : FitchMinimum N f) (hL : NativeMinimum N false l) (hI : NativeMinimum N true i) :
    f ≤ l ∧ l ≤ i ∧ i ≤ f + ((hybrids N).card : ℚ) := by
  obtain ⟨x,hx,hx'⟩ := hL.1
  obtain ⟨y,hy,hy'⟩ := hI.1
  obtain ⟨p,hp,hp'⟩ := hF.1
  refine ⟨(Round.fitch_le (project_valid hx) hF).trans
    ((between hN (project_valid hx)).1.trans ((hN.lower_bound hx).trans_eq hx')), ?_, ?_⟩
  · have hrelax : NativeFeasible N false y :=
      ⟨fun v hv s => ⟨(hy.1 _ hv s).1, (hy.1 _ hv s).2.1, by simp⟩, hy.2⟩
    exact (hL.2 _ hrelax).trans_eq hy'
  have hm := hI.2 _ (hN.lifted hp)
  rw [hN.lift_cost hp] at hm
  exact (hm.trans (between hN hp).2).trans_eq (by rw [hp'])

end SparsePPS
