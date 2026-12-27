module

public import SparsePPS.Projection

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {N : Network} {x y v u h t : ℕ}

variable {b : Bool} {a : ℕ → Bool → ℚ} {p : ℕ → ℚ}

def activate (N : Network) (p : ℕ → ℚ) (v : ℕ) (s : Bool) : ℚ :=
  if v ∈ upper N then (if s then p v else 1 - p v)
  else (if observedBelow N v s then 1 else 0)

lemma up_activation (hv : v ∈ upper N) :
    activate N p v true = p v ∧ activate N p v false = 1-p v := by
  simp [activate, hv]

lemma active_mass (hv : v ∈ upper N) : mass (activate N p) v = 1 := by
  simp [mass, activate, hv]

lemma hybrid_below (hh : h ∈ hybrids N) (hp : reaches N h v) : v ∉ upper N :=
  fun hv => (upper_iff.mp hv).2 h hh hp

lemma low_le (hp : reaches N u v) (hu : u ∉ upper N) (hv : v ∉ upper N)
    (p : ℕ → ℚ) (s : Bool) : activate N p v s ≤ activate N p u s := by
  have hi : observedBelow N v s → observedBelow N u s := by
    rintro ⟨x,hx,h,h'⟩
    exact ⟨x, hx, hp.trans h, h'⟩
  simp only [activate, hu, hv, ite_false]
  split_ifs <;> norm_num
  tauto

namespace Valid

variable (hg : Valid N)
include hg

lemma lifted (hp : ReducedFeasible N b p) : NativeFeasible N b (activate N p) := by
  have bounded (v : ℕ) (s : Bool) : 0 ≤ activate N p v s ∧ activate N p v s ≤ 1 ∧
      (b = true → activate N p v s = 0 ∨ activate N p v s = 1) := by
    unfold activate
    split
    · rename_i h
      obtain ⟨hl,hr,hi⟩ := hp.1 _ h
      cases s
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨by linarith, by linarith, fun he => by rcases hi he with hi|hi <;> simp [hi]⟩
      exact ⟨hl, hr, hi⟩
    split <;> norm_num
  refine ⟨fun v _ s => bounded v s, ?_, (active_mass hg.root_upper).le, ?_⟩
  · intro v hv s
    by_cases hu : v ∈ upper N
    · cases s <;> cases h : N.state v <;> simp [activate, hu, hp.2 _ hu hv, h]
    have hi : observedBelow N v s ↔ s = N.state v := by
      constructor
      · rintro ⟨x, _, hx, h⟩
        exact h.symm.trans (congrArg N.state (hg.leaf_simple hv hx).symm)
      exact fun he => ⟨v, hv, reaches.refl _, he.symm⟩
    simp [activate, hu, hi]
  intro v hv hn
  change mass (activate N p) v ≤ ∑ u ∈ parents N v, mass (activate N p) u
  by_cases hh : v ∈ hybrids N
  · have hsum : ∑ u ∈ parents N v, mass (activate N p) u = 2 := by
      calc
        _ = ∑ _ ∈ parents N v, (1 : ℚ) :=
          sum_congr rfl fun _ hu => active_mass (hg.above_hybrid hh (parents_iff.mp hu).2)
        _ = _ := by simp [(hybrid_iff.mp hh).2]
    rw [hsum, mass]
    linarith [(bounded v true).2.1, (bounded v false).2.1]
  obtain ⟨u, hu⟩ := card_eq_one.mp (hg.single hv hn hh)
  have he := (parents_iff.mp (show u ∈ parents N v by rw [hu]; simp)).2
  rw [hu, sum_singleton]
  by_cases hv' : v ∈ upper N
  · rw [active_mass hv', active_mass (hg.above hv' he)]
  have hu' : u ∉ upper N := by
    intro ht
    refine hv' (upper_iff.mpr ⟨hv, fun h hh' hvh => ?_⟩)
    rcases Relation.ReflTransGen.cases_tail hvh with he'|⟨a,ha,ea⟩
    · exact hh (he'.symm ▸ hh')
    have ha' := hg.parents_mem ea
    rw [hu, mem_singleton] at ha'
    exact (upper_iff.mp ht).2 _ hh' (ha' ▸ ha)
  exact add_le_add (low_le (reaches.step he) hu' hv' p false)
    (low_le (reaches.step he) hu' hv' p true)

lemma lift_fee (hp : ReducedFeasible N b p) (s : Bool) (hh : h ∈ hybrids N) :
    ∑ v ∈ down N h, fee N (activate N p) s v = due N (activate N p) s h := by
  rw [sum_eq_single_of_mem h (down_iff.mpr ⟨(hybrid_iff.mp hh).1, reaches.refl _⟩)]
  · have hn := hybrid_below hh (reaches.refl h)
    unfold fee due
    by_cases hobs : observedBelow N h s
    · rw [ite_eq_left hobs, show activate N p h s = 1 by simp [activate, hn, hobs]]
    rw [ite_eq_right hobs, show activate N p h s = 0 by simp [activate, hn, hobs]]
    unfold positive
    apply max_eq_left
    apply sub_nonpos.mpr
    refine sum_nonneg fun v hv => ?_
    have hu := hg.above_hybrid hh (parents_iff.mp hv).2
    exact ((hg.lifted hp).1 _ (upper_iff.mp hu).1 s).1
  intro v hv hn
  obtain ⟨u,hp,he⟩ := (Relation.ReflTransGen.cases_tail (down_iff.mp hv).2).resolve_left hn
  rw [fee, hg.after hh hp he, sum_singleton]
  exact max_eq_left (sub_nonpos.mpr (low_le (reaches.step he) (hybrid_below hh hp)
    (hybrid_below hh (down_iff.mp hv).2) p s))

lemma cost_congr {q : ℕ → ℚ} (he : ∀ v ∈ upper N, p v = q v) :
    ReducedCost N p = ReducedCost N q := by
  rw [reduced_eq, reduced_eq]
  congr 1
  · refine sum_congr rfl fun e h => ?_
    obtain ⟨_,hu,hv⟩ := mem_filter.mp h
    rw [he e.1 hu, he e.2 hv]
  refine sum_congr rfl fun h hh => ?_
  have hs : ∑ u ∈ parents N h, p u = ∑ u ∈ parents N h, q u :=
    sum_congr rfl fun u hu => he _ (hg.above_hybrid hh (parents_iff.mp hu).2)
  simp only [penalty, hs]

lemma lift_cost (hp : ReducedFeasible N b p) : NativeCost N (activate N p) = ReducedCost N p := by
  have ha := hg.lifted hp
  have he : ∀ v ∈ upper N, project (activate N p) v = p v :=
    fun _ hv => (up_activation hv).1
  rw [← hg.cost_congr he, reduced_eq, hg.partition, hg.upper_fee ha]
  congr 1
  refine sum_congr rfl fun h hh => ?_
  unfold charge
  rw [sum_add_distrib, hg.lift_fee hp _ hh, hg.lift_fee hp _ hh, hg.penalty_eq hh ha, add_comm]

end Valid

theorem exact_elimination (N : Network) (hN : Valid N) (integer : Bool) (c : ℚ) :
    (∃ a, NativeFeasible N integer a ∧ NativeCost N a ≤ c) ↔
    (∃ p, ReducedFeasible N integer p ∧ ReducedCost N p ≤ c) := by
  constructor
  · rintro ⟨a,ha,hc⟩
    exact ⟨project a, project_valid ha, (hN.lower_bound ha).trans hc⟩
  rintro ⟨p,hp,hc⟩
  exact ⟨activate N p, hN.lifted hp, (hN.lift_cost hp).trans_le hc⟩

end SparsePPS
