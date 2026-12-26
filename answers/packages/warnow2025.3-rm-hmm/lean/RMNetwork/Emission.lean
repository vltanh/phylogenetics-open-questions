module
public import RMNetwork.Distance
public import RMNetwork.Shape
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

section Increments
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

private lemma recover_states (root : V) (P : V → V) (rank : V → ℕ)
    (order : ∀ v, v ≠ root → rank (P v) < rank v) :
    ∃ F : (V → Fin q) ≃ (V → Fin q),
      (∀ z v, v ≠ root → F z v = z v + F z (P v)) ∧
      ∀ (z : V → Fin q) x y a, x ≠ y → rank y ≤ rank x →
        F (Function.update z x a) y = F z y := by
  let delta (f : V → Fin q) (v : V) := if v = root then f v else f v - f (P v)
  have unique (f g : V → Fin q) (y : V)
      (h : ∀ v, rank v < rank y ∨ v = y → delta f v = delta g v) : f y = g y := by
    induction y using (measure rank).wf.induction with
    | h y ih =>
      have hy := h y (.inr rfl)
      by_cases e : y = root
      · simpa only [delta, ite_eq_left e] using hy
      have hp := order y e
      have parent : f (P y) = g (P y) := by
        apply ih (P y) hp
        intro v hv
        rcases hv with lt | rfl
        · exact h v (.inl (lt.trans hp))
        · exact h _ (.inl hp)
      simpa [delta, e, parent] using hy
  have inj : Function.Injective delta :=
    fun f g h => funext fun y => unique f g y (fun v _ => congrFun h v)
  let D := Equiv.ofBijective delta (Finite.injective_iff_bijective.mp inj)
  have back (z : V → Fin q) : delta (D.symm z) = z := D.apply_symm_apply z
  refine ⟨D.symm, ?_, ?_⟩
  · intro z v ne
    apply sub_eq_iff_eq_add.mp
    simpa only [delta, ite_eq_right ne] using congrFun (back z) v
  · intro z x y a ne le
    apply unique
    intro v hv
    have e : v ≠ x := by
      rintro rfl
      rcases hv with lt | eq
      · exact (not_lt_of_ge le lt)
      · exact ne eq
    rw [back, back, Function.update_of_ne e]

private def increment (root : V) (μ : ℝ) (x : V) (a : Fin q) : ℝ :=
  if x = root then 1 / (q:ℝ) else μ + (if a = 0 then 1 - q * μ else 0)

private def mass (root : V) (μ : ℝ) (z : V → Fin q) : ℝ :=
  ∏ i, increment root μ i (z i)

omit [Fintype V] in
private lemma increment_sum (root : V) (μ : ℝ) (x : V) :
    ∑ a : Fin q, increment root μ x a = 1 := by
  by_cases h : x = root
  · simp [increment, h, NeZero.ne q]
  · simp [increment, h, sum_add_distrib]

private lemma mass_sum (root : V) (μ : ℝ) :
    ∑ z : V → Fin q, mass root μ z = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : V => Fin q) (increment root μ)]
  simp [increment_sum]

private lemma resample (root : V) (μ : ℝ) (x : V) (g : (V → Fin q) → ℝ) :
    (∑ z, mass root μ z * g z) =
    ∑ z, mass root μ z * ∑ a, increment root μ x a * g (Function.update z x a) := by
  let swap (p : (V → Fin q) × Fin q) := (Function.update p.1 x p.2, p.1 x)
  have inv : Function.Involutive swap := by
    intro p
    simp [swap]
  let φ (p : (V → Fin q) × Fin q) :=
    mass root μ p.1 * (increment root μ x p.2 * g p.1)
  have scale (z : V → Fin q) (a : Fin q) :
      mass root μ (Function.update z x a) * increment root μ x (z x) =
      mass root μ z * increment root μ x a := by
    unfold mass
    have e : (∏ i ∈ univ.erase x, increment root μ i ((Function.update z x a) i)) =
        ∏ i ∈ univ.erase x, increment root μ i (z i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [← prod_erase_mul _ _ (mem_univ x), ← prod_erase_mul _ (fun i =>
      increment root μ i (z i)) (mem_univ x), e, Function.update_self, mul_right_comm]
  calc
    _ = ∑ p, φ p := by
      rw [Fintype.sum_prod_type]
      simp only [φ, ← mul_sum, ← sum_mul, increment_sum, one_mul]
    _ = ∑ p, φ (swap p) := (Equiv.sum_comp (inv.toPerm swap) φ).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [φ, swap, ← mul_assoc, scale]

private def coincidence (root : V) (μ : ℝ) (F : (V → Fin q) ≃ (V → Fin q)) (u v : V) : ℝ :=
  ∑ z, mass root μ z * (if F z u = F z v then 1 else 0)

private lemma coincidence_step (root : V) (P : V → V) (rank : V → ℕ) (μ : ℝ)
    (F : (V → Fin q) ≃ (V → Fin q))
    (recov : ∀ z v, v ≠ root → F z v = z v + F z (P v))
    (keep : ∀ (z : V → Fin q) x y a, x ≠ y → rank y ≤ rank x →
      F (Function.update z x a) y = F z y)
    (u v : V) (hne : u ≠ root) (hp : rank (P u) < rank u) (ne : u ≠ v) (le : rank v ≤ rank u) :
    coincidence root μ F u v = μ + (1 - q * μ) * coincidence root μ F (P u) v := by
  have parent : u ≠ P u := fun eq => hp.ne (congrArg rank eq.symm)
  have event (z : V → Fin q) :
      (∑ a, increment root μ u a * (if F (Function.update z u a) u =
        F (Function.update z u a) v then 1 else 0)) =
      μ + (1 - q * μ) * (if F z (P u) = F z v then 1 else 0) := by
    simp_rw [recov _ u hne, Function.update_self, keep z _ _ _ parent hp.le,
      keep z _ _ _ ne le, ← eq_sub_iff_add_eq, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]
    simp only [increment, ite_eq_right hne, sub_eq_zero]
    simp [eq_comm]
  unfold coincidence
  rw [resample root μ u]
  simp_rw [event, mul_add, sum_add_distrib, ← sum_mul, mass_sum, one_mul]
  rw [mul_sum]
  exact congrArg (μ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private lemma coincidence_metric {X : Type} (A : Arbor X V)
    (h : A.Sound) (live : ∀ v, A.live v)
    (P : V → V) (pick : A.Pick P)
    (alphabet : 2 ≤ q) (μ : ℝ) (F : (V → Fin q) ≃ (V → Fin q))
    (recov : ∀ z v, v ≠ A.root → F z v = z v + F z (P v))
    (keep : ∀ (z : V → Fin q) x y a, x ≠ y → A.rank y ≤ A.rank x →
      F (Function.update z x a) y = F z y)
    (u v : V) : ((q : ℝ) * coincidence A.root μ F u v - 1) / (q - 1 : ℝ) =
      (1 - q * μ) ^ A.dist P u v := by
  have source (x y : V) (ne : x ≠ y) (le : A.rank y ≤ A.rank x) : x ≠ A.root := by
    intro he
    subst x
    exact (not_lt_of_ge le) (h.before (live y) ne.symm)
  have sym (x y : V) : coincidence A.root μ F x y = coincidence A.root μ F y x := by
    simp [coincidence, eq_comm]
  induction n : A.rank u + A.rank v using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases ne : u = v
    · subst v
      have hq : (q : ℝ)-1 ≠ 0 :=
        (sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))).ne'
      simp [coincidence, mass_sum, Arbor.self, hq]
    by_cases le : A.rank v ≤ A.rank u
    · have sn := source u v ne le
      have e := pick u (live u) sn
      have hp := h.order e
      have step := coincidence_step A.root P A.rank μ F recov keep u v sn hp ne le
      rw [Arbor.down_left h e ne le, pow_succ,
        ← ih (A.rank (P u) + A.rank v) (by omega) (P u) v rfl, step]
      ring
    · have lt := lt_of_not_ge le
      have sn := source v u (Ne.symm ne) lt.le
      have e := pick v (live v) sn
      have hp := h.order e
      have step := coincidence_step A.root P A.rank μ F recov keep v u sn hp (Ne.symm ne) lt.le
      rw [Arbor.down_right h e ne lt, pow_succ,
        ← ih (A.rank u + A.rank (P v)) (by omega) u (P v) rfl,
        sym u v, step, sym _ u]
      ring

end Increments

private lemma arc_product {n r q : ℕ} [NeZero q] (N : Network n r) (s : Choice r)
    (root : Vertex n r) (P : Vertex n r → Vertex n r)
    (arcs : ∀ u v, (u,v) ∈ N.switchArcs s ↔ v ≠ root ∧ u = P v)
    (μ : ℝ) (F : (Vertex n r → Fin q) ≃ (Vertex n r → Fin q))
    (recov : ∀ z v, v ≠ root → F z v = z v + F z (P v)) (z : Vertex n r → Fin q) :
    (1/(q:ℝ)) * (∏ uv ∈ N.switchArcs s, mutation μ (F z uv.1) (F z uv.2)) =
      mass root μ z := by
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ root)]
  have ini : increment root μ root (z root) = 1/(q:ℝ) := by simp [increment]
  rw [ini]
  congr 1
  symm
  refine prod_bij (fun i _ => (P i,i)) (fun i hi =>
    (arcs _ _).mpr ⟨(mem_erase.mp hi).1, rfl⟩) ?_ ?_ ?_
  · exact fun i _ j _ eq => congrArg Prod.snd eq
  · rintro ⟨u,v⟩ h
    obtain ⟨e,rfl⟩ := (arcs _ _).mp h
    exact ⟨v,mem_erase.mpr ⟨e, mem_univ _⟩,rfl⟩
  · intro i hi
    have ne := (mem_erase.mp hi).1
    simp only [increment, ite_eq_right ne, mutation, recov _ i ne,
      Nat.cast_sub (NeZero.one_le : 1 ≤ q), Nat.cast_one]
    by_cases e : z i = 0
    · simp [e]
      ring
    · simp [e]

private lemma emission_average {n r q : ℕ} [NeZero q] (N : Network n r) (s : Choice r)
    (root : Vertex n r) (P : Vertex n r → Vertex n r)
    (arcs : ∀ u v, (u,v) ∈ N.switchArcs s ↔ v ≠ root ∧ u = P v)
    (μ : ℝ) (F : (Vertex n r → Fin q) ≃ (Vertex n r → Fin q))
    (recov : ∀ z v, v ≠ root → F z v = z v + F z (P v)) (g : Pattern n q → ℝ) :
    (∑ w, emission N μ s w * g w) = ∑ z, mass root μ z * g (fun i => F z (N.leaf i)) := by
  simp_rw [emission, mul_assoc, sum_mul, ite_mul, zero_mul]
  rw [← mul_sum, sum_comm, ← Equiv.sum_comp F, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun i => F z (N.leaf i))]
  · rw [ite_eq_left (fun _ => rfl), ← mul_assoc, arc_product N s root P arcs μ F recov]
  · intro b _ ne
    exact ite_eq_right (fun eq => ne (funext eq).symm)
  · simp

theorem emission_metric {n r q : ℕ} (N : Network n r)
    (A : Arbor (Fin n) (Vertex n r)) (h : A.Sound) (live : ∀ v, A.live v)
    (tips : ∀ x, A.tip x = N.leaf x)
    (s : Choice r) (P : Vertex n r → Vertex n r) (pick : A.Pick P)
    (arcs : ∀ u v, (u,v) ∈ N.switchArcs s ↔ v ≠ A.root ∧ u = P v)
    (alphabet : 2 ≤ q) (μ p : ℝ) (params : Admissible q μ p) :
    (∑ w : Pattern n q, emission N μ s w = 1) ∧
    (∀ w : Pattern n q, 0 ≤ emission N μ s w) ∧
    ∀ x y, ((q : ℝ) * (∑ w : Pattern n q,
      if w x = w y then emission N μ s w else 0) - 1) / (q - 1 : ℝ) =
        (1 - q * μ) ^ A.length P x y := by
  have hq : 0 < q := by omega
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨F,recov,keep⟩ := recover_states (q := q) A.root P A.rank
    (fun x ne => h.order (pick x (live x) ne))
  have expect := emission_average N s A.root P arcs μ F recov
  refine ⟨?_, ?_, ?_⟩
  · simpa [mass_sum] using expect (fun _ => 1)
  · intro w
    unfold emission
    apply mul_nonneg (by positivity)
    refine sum_nonneg fun f _ => ?_
    split
    · refine prod_nonneg fun uv _ => ?_
      unfold mutation
      split
      · have lt := (lt_div_iff₀ (by positivity : (0:ℝ) < q)).mp params.2.1
        rw [Nat.cast_sub hq, Nat.cast_one]
        nlinarith [params.1]
      · exact params.1.le
    · exact le_rfl
  · intro x y
    have agree : (∑ w : Pattern n q, if w x = w y then emission N μ s w else 0) =
        coincidence A.root μ F (A.tip x) (A.tip y) := by
      simpa [coincidence, tips] using expect (fun w => if w x = w y then 1 else 0)
    rw [agree]
    exact coincidence_metric A h live P pick alphabet μ F recov keep (A.tip x) (A.tip y)

end RMNetwork
