module

public import RootedEdgeSupport.Model

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


theorem orientation_unique {V : Type u} {adjacent p q : V → V → Prop}
    {depth : V → ℕ}
    (hp : ∀ x y, p x y ↔ awayFromEntry adjacent depth x y)
    (hq : ∀ x y, q x y ↔ awayFromEntry adjacent depth x y) :
    p = q := by
  funext x y
  exact propext ((hp x y).trans (hq x y).symm)

lemma forced {V : Type u} {p q : V → V → Prop}
    (hp : forestData p) (hq : forestData q)
    (edges : forget p = forget q) (roots : entry p = entry q) :
    ∀ x y, p x y → q x y := by
  obtain ⟨f,larger⟩ := hp.1
  suffices ∀ n x, f x < n → ∀ y, p x y → q x y from
    fun x => this (f x + 1) x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x h;omega
  | succ k ih =>
    intro x hx y h
    have e : forget q x y := by rw [← edges];exact Or.inl h
    rcases e with d|d
    · exact d
    exfalso
    have no : ¬entry p x := by rw [roots]; exact fun b => b ⟨y,d⟩
    obtain ⟨z,hz⟩ := not_not.mp no
    have lt := larger z x hz
    have zy := hq.2 (ih z (by omega) x hz) d
    have := larger x y h
    rw [zy] at lt
    omega

theorem orientation_recovery {V : Type u} {p q : V → V → Prop}
    (hp : forestData p) (hq : forestData q)
    (edges : forget p = forget q) (roots : entry p = entry q) : p = q := by
  funext x y
  exact propext ⟨forced hp hq edges roots x y, forced hq hp edges.symm roots.symm x y⟩

variable {V : Type u} {d : V → V → Prop} {x y z : V} {i j : ℕ}

lemma MovePath.join (p : MovePath d x y i) (q : MovePath d y z j) :
    MovePath d x z (i+j) := by
  induction p with
  | nil => simpa using q
  | cons a _ ih => rw [Nat.succ_add];exact .cons a (ih q)

lemma MovePath.back (rev : ∀ ⦃x y⦄, d x y → d y x) (p : MovePath d x y i) :
    MovePath d y x i := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih => exact ih.join (.cons (rev a) (.nil _))

lemma length_lower (p : MovePath d x y i) : editDistance d x y ≤ i :=
  Nat.sInf_le (s := {n | MovePath d x y n}) p

lemma optimal (g : MoveGraph V) (x y : V) :
    MovePath g.adjacent x y (editDistance g.adjacent x y) :=
  Nat.sInf_mem (s := {n | MovePath g.adjacent x y n}) (g.connected x y)

theorem edit_metric {V : Type u} (g : MoveGraph V) :
    IsNatMetric (editDistance g.adjacent) := by
  refine ⟨?_,?_,fun a b c => length_lower ((optimal g a b).join (optimal g b c))⟩
  · intro a b
    constructor
    · intro h
      have p := optimal g a b
      rw [h] at p
      cases p
      rfl
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (length_lower (.nil _))
  · intro a b
    exact Nat.le_antisymm (length_lower ((optimal g b a).back g.reversible))
      (length_lower ((optimal g a b).back g.reversible))

lemma one_or_less (step : d x y) : editDistance d x y ≤ 1 :=
  length_lower (.cons step (.nil _))

lemma exact_one {V : Type u} {x y : V} {d : V → V → ℕ} (metric : IsNatMetric d)
    (diff : x ≠ y) (le : d x y ≤ 1) : d x y = 1 := by
  have : d x y ≠ 0 := fun h => diff ((metric.1 x y).mp h)
  omega

lemma injects {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P) :
    Function.Injective M.mark := by
  intro r s h
  exact Option.some.inj ((M.recovered r).symm.trans
    ((congrArg M.recover h).trans (M.recovered s)))

theorem rooted_metric {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P) :
    IsNatMetric (rootDistance M) := by
  have h := edit_metric M.graph
  exact ⟨fun x y => (h.1 _ _).trans (injects M).eq_iff,
    fun _ _ => h.2.1 _ _,fun _ _ _ => h.2.2 _ _ _⟩

theorem marked_move_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (step : M.graph.adjacent (M.mark r) (M.mark s)) :
    rootDistance M r s = 1 := by
  exact exact_one (rooted_metric M) different (one_or_less step)

theorem rooting_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (same : M.project r = M.project s) :
    rootDistance M r s = 1 := by
  exact marked_move_distance_one M different (M.moveMarker r s different same)

theorem lift_metric {R : Type u} {P : Type w} [DecidableEq R]
    (p : R → P) (d : P → P → ℕ) (metric : IsNatMetric d) :
    IsNatMetric (liftDistance p d) := by
  unfold IsNatMetric liftDistance
  refine ⟨?_,?_,?_⟩
  · intro a b
    by_cases h : a = b
    · subst b;simp [(metric.1 _ _).mpr rfl]
    · simp [h]
  · intro a b
    rw [metric.2.1 (p a) (p b)]
    simp only [eq_comm (a := a) (b := b)]
  · intro a b c
    have := metric.2.2 (p a) (p b) (p c)
    by_cases h : a = b
    · subst b;omega
    · rw [ite_eq_right h]
      split_ifs <;> omega

theorem projected_metric {R : Type u} {S : Type v} {P : Type w} [DecidableEq R] (M : MarkerModel R S P) :
    IsNatMetric (projectedDistance M) := by
  exact lift_metric M.project _ (edit_metric M.unmarkedGraph)

theorem projected_move_distance_one {R : Type u} {S : Type v} {P : Type w} [DecidableEq R]
    (M : MarkerModel R S P) {r s : R} (different : r ≠ s)
    (step : M.unmarkedGraph.adjacent (M.project r) (M.project s)) :
    projectedDistance M r s = 1 := by
  apply exact_one (projected_metric M) different
  exact max_le (one_or_less step) (by split <;> omega)


theorem charge_test (budget edits k : ℕ) (h : 0 < budget) :
    charge budget edits ≤ k ↔ edits ≤ k * budget := by
  unfold charge
  rw [Nat.div_le_iff_le_mul h]
  omega

theorem charge_metric {S : Type v} (d : S → S → ℕ) (metric : IsNatMetric d)
    (budget : ℕ) (h : 0 < budget) :
    IsNatMetric (capped d budget) := by
  unfold IsNatMetric capped
  refine ⟨?_,fun x y => by rw [metric.2.1 x y],?_⟩
  · intro x y
    rw [← Nat.le_zero, charge_test _ _ 0 h, Nat.zero_mul, Nat.le_zero]
    exact metric.1 x y
  · intro x y z
    have ge (a : ℕ) := (charge_test budget a _ h).mp (le_refl _)
    rw [charge_test _ _ _ h, Nat.add_mul]
    exact (metric.2.2 x y z).trans (Nat.add_le_add (ge _) (ge _))

theorem uniform_response {R : Type u} {S : Type v} [DecidableEq R]
    (p : R → S) (d : S → S → ℕ) (metric : IsNatMetric d)
    (budget : ℕ) (h : 0 < budget) (r s : R) (ne : r ≠ s) :
    liftDistance p (capped d budget) r s = 1 ↔ d (p r) (p s) ≤ budget := by
  have m := lift_metric p _ (charge_metric d metric budget h)
  constructor
  · intro e
    have le : charge budget (d (p r) (p s)) ≤ 1 := (le_max_left _ _).trans e.le
    simpa using (charge_test _ _ 1 h).mp le
  · intro le
    apply exact_one m ne
    exact max_le ((charge_test _ _ _ h).mpr (by simpa using le)) (by split <;> omega)

end RootedEdgeSupport
