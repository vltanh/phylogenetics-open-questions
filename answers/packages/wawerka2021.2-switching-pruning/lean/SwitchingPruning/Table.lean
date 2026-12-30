module

public import SwitchingPruning.Bellman

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem sweep_spec {V A : Type*} [DecidableEq V] (E : V → V → Prop)
    (init : A) (step : V → (V → A) → A) (f : V → A)
    (update : ∀ u prev, (∀ v, E u v → prev v = f v) → step u prev = f u)
    {order : List V} (ho : Ordered E order) :
    ∀ u ∈ order, sweep init step order u = f u := by
  induction order with
  | nil => simp
  | cons x xs ih =>
    intro u hu
    by_cases h : u = x
    · subst u
      simp only [sweep, ite_eq_left rfl]
      exact update _ _ (fun v he => ih ho.2 v (ho.1 v he))
    simp only [sweep, ite_eq_right h]
    exact ih ho.2 u ((List.mem_cons.mp hu).resolve_left h)

theorem cache_spec {V A : Type*} [DecidableEq V] (init : A) (f : V → A) (order : List V) :
    ∀ u ∈ order, sweep init (fun v _ => f v) order u = f u := by
  have ho : Ordered (fun _ _ => False) order := by
    induction order with
    | nil => trivial
    | cons _ _ ih => exact ⟨fun _ h => h.elim, ih⟩
  exact sweep_spec _ _ _ f (fun _ _ _ => rfl) ho

theorem row_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order)
    {f : V → Option ℕ} (hf : ∀ u, f u = optimum (Exact E c g u)) :
    makeRow children c order f = semantic E c g := by
  have here : sweep none (fun u _ => f u) order = (semantic E c g).here := by
    funext u
    exact (cache_spec none f order u (allV u)).trans (hf u)
  simp only [makeRow, here]
  have below : sweep none (belowStep children c (semantic E c g).here) order =
      (semantic E c g).below := by
    funext u
    exact sweep_spec E _ _ (semantic E c g).below (transit_step E c g children adj) ho u (allV u)
  rw [below]

theorem table_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order) :
    table children c order g = semantic E c g := by
  induction g with
  | tip x =>
    rw [table]
    exact row_spec c _ adj allV ho (tip_value _ _ x)
  | fork g h ha hb =>
    rw [table, ha, hb]
    exact row_spec c _ adj allV ho (fork_step E c g h children adj)

theorem value_spec {V : Type*} [DecidableEq V] {E : V → V → Prop} (c : V → V → ℕ)
    (g : Gene V) {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {order : List V} (allV : ∀ u, u ∈ order) (ho : Ordered E order) :
    value children c order g = optimum (Score E c g) := by
  unfold value
  rw [table_spec c g adj allV ho]
  apply finite_min
  · intro k hk
    obtain ⟨u, _, he⟩ := List.mem_filterMap.mp hk
    obtain ⟨t, hg, ht, _, hv⟩ := (optimum_attained he).1
    exact ⟨t, hg, ht, hv⟩
  · rintro n ⟨t, hg, ht, rfl⟩
    have hx : Exact E c g t.top (t.cost c) := ⟨t, hg, ht, rfl, rfl⟩
    obtain ⟨k, hk, hle⟩ := optimum_le hx
    exact ⟨k, List.mem_filterMap.mpr ⟨t.top, allV _, hk⟩, hle⟩

end

end SwitchingPruning
