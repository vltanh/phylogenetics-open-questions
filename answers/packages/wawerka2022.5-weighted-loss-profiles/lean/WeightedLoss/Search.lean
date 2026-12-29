module
public import WeightedLoss.Assignment
public import WeightedLoss.Frontier

@[expose] public section
namespace WeightedLoss

lemma smaller {g : Gene} {h : Host} {i : ℕ} (d : SplitAt g h i) (b : Bool) :
    (h.assign i b).vars.card < h.vars.card :=
  lt_of_le_of_lt (Finset.card_le_card (assign_vars h i b))
    (Finset.card_erase_lt_of_mem (dispute_active d))

theorem search_terminates (g : Gene) (h : Host) : ∃ A k, Search g h A k := by
  by_cases e : Ready g h
  · exact ⟨_,_,.stop e⟩
  obtain ⟨i,d⟩ := pivot_exists e
  obtain ⟨a,x,u⟩ := search_terminates g (h.assign i false)
  obtain ⟨b,y,v⟩ := search_terminates g (h.assign i true)
  exact ⟨_,_,.branch d u v⟩
termination_by h.vars.card
decreasing_by all_goals exact smaller d _

theorem search_exact {g : Gene} {h : Host} {A : Set Score} {k : ℕ} (e : Search g h A k) :
    A = pareto (displayed g h) := by
  induction e with
  | stop p => exact ready_exact p
  | @branch h i a b x y _ _ _ u v => rw [u,v,frontier_union,← displayed_split]

theorem search_calls {g : Gene} {h : Host} {A : Set Score} {k : ℕ} (e : Search g h A k) :
    k + 1 ≤ 2^(h.vars.card + 1) := by
  induction e with
  | @stop h _ =>
    have hp : 0 < (2:ℕ)^h.vars.card := by positivity
    rw [pow_succ]
    omega
  | @branch h i a b x y d _ _ u v =>
    have w (b : Bool) : (2:ℕ)^((h.assign i b).vars.card+1) ≤ 2^h.vars.card :=
      Nat.pow_le_pow_right (by decide) (smaller d b)
    have hu := u.trans (w false)
    have hv := v.trans (w true)
    rw [pow_succ]
    omega

theorem search_weighted {g : Gene} {h : Host} {A : Set Score} {k : ℕ} (e : Search g h A k)
    (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) {p : Score} (hp : p ∈ displayed g h) :
    ∃ q ∈ A, (∃ θ, q ∈ relaxed g (h.prune θ)) ∧ weightedCost α β q ≤ weightedCost α β p := by
  obtain ⟨q,hq,u,v⟩ := pareto_below hp
  rw [search_exact e]
  refine ⟨q,hq,hq.1,?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) ha)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) hb)

end WeightedLoss
