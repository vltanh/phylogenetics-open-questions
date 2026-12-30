module

public import Bicomb.OrderMass

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

section UniformOrders

variable {α : Type} {keep : α → Bool} {a : α}

/-- Deleting a prescribed symbol erases its insertion location. -/
private theorem erase_insertion (ha : keep a = false) {l v : List α}
    (hv : v ∈ List.permutations'Aux a l) :
    v.filter keep = l.filter keep := by
  induction l generalizing v with
  | nil =>
    simp [List.permutations'Aux] at hv
    simp [hv, ha]
  | cons b l ih =>
    rw [List.permutations'Aux, List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp [ha]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      simp [List.filter_cons, ih hu]

private theorem count_insertions (ha : keep a = false) (q : List α → Bool)
    (n : ℕ) (ps : List (List α)) (hn : ∀ l ∈ ps, l.length = n) :
    ((ps.flatMap (List.permutations'Aux a)).filter fun v => q (v.filter keep)).length =
      (ps.filter fun l => q (l.filter keep)).length * (n + 1) := by
  induction ps with
  | nil => simp
  | cons l ps ih =>
    have hl := hn l (by simp)
    have ih' := ih (fun u hu => hn u (by simp [hu]))
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih']
    by_cases h : q (l.filter keep) = true
    · have he : (List.permutations'Aux a l).filter (fun v => q (v.filter keep)) =
          List.permutations'Aux a l :=
        List.filter_eq_self.mpr fun _ hv => by rw [erase_insertion ha hv, h]
      rw [he, List.length_permutations'Aux, hl]
      simp [h, add_mul, add_comm]
    · have he : (List.permutations'Aux a l).filter (fun v => q (v.filter keep)) = [] :=
        List.filter_eq_nil_iff.mpr fun _ hv => by rw [erase_insertion ha hv]; exact h
      simp [he, h]

private theorem uniform_filter_one (ha : keep a = false) (l : List α)
    (q : List α → Prop) [DecidablePred q] :
    uniformMass (a :: l).permutations (fun v => q (v.filter keep)) =
      uniformMass l.permutations (fun v => q (v.filter keep)) := by
  let P : List α → Bool := fun v => decide (q (v.filter keep))
  have hc : ((a :: l).permutations.filter P).length =
      (l.permutations.filter P).length * (l.length + 1) := by
    rw [((List.permutations_perm_permutations' (a :: l)).filter P).length_eq,
      ((List.permutations_perm_permutations' l).filter P).length_eq, List.permutations']
    exact count_insertions ha (fun v => decide (q v)) l.length l.permutations'
      fun _ hv => (List.mem_permutations'.mp hv).length_eq
  unfold uniformMass eventCount
  rw [hc, List.length_permutations, List.length_permutations, List.length_cons,
    Nat.factorial_succ, Nat.mul_comm (l.length + 1), Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

/-- The order induced on any prescribed subalphabet of a uniform permutation is uniform. -/
theorem uniform_filter_permutations (l : List α) (keep : α → Bool) (q : List α → Prop)
    [DecidablePred q] :
    uniformMass l.permutations (fun v => q (v.filter keep)) =
      uniformMass (l.filter keep).permutations q := by
  have drop (u : List α) (hu : ∀ a ∈ u, keep a = false) (v : List α) :
      uniformMass (u ++ v).permutations (fun w => q (w.filter keep)) =
        uniformMass v.permutations (fun w => q (w.filter keep)) := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [List.cons_append, uniform_filter_one (hu a (by simp))]
      exact ih (fun b hb => hu b (by simp [hb]))
  have he : ((l.filter fun a => !keep a) ++ l.filter keep).Perm l :=
    List.perm_append_comm.trans (List.filter_append_perm keep l)
  rw [← uniformMass_perm he.permutations, drop _ (by simp)]
  apply uniformMass_congr
  intro v hv
  have hkeep : v.filter keep = v :=
    List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp ((List.mem_permutations.mp hv).mem_iff.mp h)).2
  rw [hkeep]

end UniformOrders

theorem erase_order {x s : Labels} {l : List ℕ} (hl : l ∈ orders x) (hsub : s ⊆ x) :
    (l.filter fun i => decide (i ∈ s)) ∈ orders s := by
  obtain ⟨hn, rfl⟩ := mem_orders.mp hl
  refine mem_orders.mpr ⟨hn.filter _, ?_⟩
  ext i
  simp [and_iff_right_of_imp (show i ∈ s → i ∈ l from
    fun h => List.mem_toFinset.mp (hsub h))]

theorem uniform_erase_history {x s : Labels} (hsub : s ⊆ x)
    (q : Word → Prop) [DecidablePred q] :
    uniformMass (histories x) (fun w => q (eraseTo w s)) =
      uniformMass (histories s) q := by
  have hperm := erase_history (x := x) (w := none :: (x.sort (· ≤ ·)).map some)
    (List.mem_permutations.mpr (List.Perm.refl _)) hsub
  unfold eraseTo
  rw [histories, uniform_filter_permutations]
  exact uniformMass_perm (List.mem_permutations.mp hperm).permutations q

theorem uniform_erase_order {x s : Labels} (hsub : s ⊆ x)
    (q : List ℕ → Prop) [DecidablePred q] :
    uniformMass (orders x) (fun l => q (l.filter fun i => decide (i ∈ s))) =
      uniformMass (orders s) q := by
  have hperm := erase_order (x := x) (l := x.sort (· ≤ ·))
    (List.mem_permutations.mpr (List.Perm.refl _)) hsub
  rw [orders, uniform_filter_permutations]
  exact uniformMass_perm (List.mem_permutations.mp hperm).permutations q

theorem marked_sampling : SamplingConsistent markedLaw := by
  intro x s hs hsub t
  rw [marked_mass (hs.mono hsub)]
  refine Eq.trans ?_ (uniform_erase_history hsub (fun v => tree v = t))
  exact uniformMass_congr fun _ hw => by rw [history_restrict hw hs hsub]

theorem comb_sampling : SamplingConsistent combLaw := by
  intro x s hs hsub t
  rw [comb_mass (hs.mono hsub)]
  refine Eq.trans ?_ (uniform_erase_order hsub (fun l => comb l = t))
  exact uniformMass_congr fun _ _ => by rw [restrict_comb]

end Bicomb
