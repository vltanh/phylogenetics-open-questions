module

public import CoopMinimumFaces.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {g : PlaneMap} {u v z a : ℕ}

@[simp] theorem twin_left (i : ℕ) : twin (2 * i) = 2 * i + 1 := by
  unfold twin
  split <;> omega

@[simp] theorem twin_right (i : ℕ) : twin (2 * i + 1) = 2 * i := by
  unfold twin
  split <;> omega

theorem dart_parity (a : ℕ) : ∃ i, a = 2 * i ∨ a = 2 * i + 1 := ⟨a / 2, by omega⟩

@[simp] theorem twin_twin (a : ℕ) : twin (twin a) = a := by
  obtain ⟨i, rfl | rfl⟩ := dart_parity a <;> simp

theorem twin_ne (a : ℕ) : twin a ≠ a := by
  obtain ⟨i, rfl | rfl⟩ := dart_parity a <;> simp

@[simp] theorem in_dartSet {i : ℕ} : i ∈ dartSet g ↔ i < 2 * g.edges.length := mem_range

@[simp] theorem twin_dart : twin a ∈ dartSet g ↔ a ∈ dartSet g := by
  obtain ⟨i, rfl | rfl⟩ := dart_parity a <;> simp <;> omega

theorem in_edges (ha : a ∈ dartSet g) : edgeAt g a ∈ g.edges := by
  have := in_dartSet.mp ha
  unfold edgeAt
  rw [List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem ..

@[simp] theorem edgeAt_twin : edgeAt g (twin a) = edgeAt g a := by
  have : twin a / 2 = a / 2 := by unfold twin; split <;> omega
  simp [edgeAt, this]

theorem source_mem (h : validRotation g) (ha : a ∈ dartSet g) : source g a ∈ g.vertices := by
  unfold source
  split
  · exact (h.1 _ (in_edges ha)).1
  · exact (h.1 _ (in_edges ha)).2

theorem dart_of_edge {e : WeightedEdge} (he : e ∈ g.edges) :
    ∃ a ∈ dartSet g, source g a = e.left ∧ source g (twin a) = e.right ∧ edgeAt g a = e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hh : edgeAt g (2*i) = g.edges[i] := by simp [edgeAt, hi]
  have hodd : (2*i+1) % 2 ≠ 0 := by omega
  refine ⟨2*i, in_dartSet.mpr (by omega), by simp [source, hh], ?_, hh⟩
  unfold source
  rw [edgeAt_twin, hh, twin_left, ite_eq_right hodd]

theorem terminal_mem {i : ℕ} (hi : i < g.terminals.length) : taxon g i ∈ g.terminals := by
  simp [taxon, hi]

theorem follows.append {A B : List ℕ} (ha : follows g u A v) (hb : follows g v B z) :
    follows g u (A ++ B) z := by
  induction A generalizing u with
  | nil => have : u = v := ha; subst u; exact hb
  | cons a A ih => exact ⟨ha.1, ha.2.1, ih ha.2.2⟩

abbrev total {α : Type} (w : α → ℚ) (p : List α) : ℚ := (p.map w).sum

theorem scaled_total {L : List ℚ} (nonneg : ∀ x ∈ L, 0 ≤ x) (p : List ℚ)
    (hp : ∀ x ∈ p, x ∈ L) : ∃ n : ℕ, p.sum * ↑(L.map Rat.den).prod = n := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons x p ih =>
    have hx := hp x (by simp)
    obtain ⟨m, hm⟩ := ih fun y hy => hp y (List.mem_cons_of_mem _ hy)
    obtain ⟨r, hr⟩ := List.dvd_prod (List.mem_map_of_mem (f := Rat.den) hx)
    refine ⟨x.num.toNat * r + m, ?_⟩
    rw [List.sum_cons, add_mul, hm, hr, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← mul_assoc,
      Rat.mul_den_eq_num, ← Int.cast_natCast x.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (nonneg x hx))]

theorem finite_cost_minimum {α : Type} (w : α → ℚ) {L : List ℚ}
    (nonneg : ∀ x ∈ L, 0 ≤ x) {P : List α → Prop}
    (hs : ∀ p, P p → ∀ x ∈ p, w x ∈ L) (h : ∃ p, P p) :
    ∃ p, P p ∧ ∀ q, P q → total w p ≤ total w q := by
  let N := (L.map Rat.den).prod
  have N0 : N ≠ 0 := by
    apply List.prod_ne_zero
    rintro hzero
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hzero
    exact x.den_ne_zero hx
  have np : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero N0
  have scale : ∀ p, P p → ∃ n : ℕ, total w p * ↑N = n := by
    intro p hp
    apply scaled_total nonneg
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hs p hp a ha
  have ex : ∃ n : ℕ, ∃ p, P p ∧ total w p * ↑N = n := by
    obtain ⟨p, hp⟩ := h
    obtain ⟨n, hn⟩ := scale p hp
    exact ⟨n, p, hp, hn⟩
  obtain ⟨p, hp, he⟩ := Nat.find_spec ex
  refine ⟨p, hp, fun q hq => ?_⟩
  obtain ⟨m, hm⟩ := scale q hq
  apply (mul_le_mul_iff_left₀ np).mp
  rw [he, hm]
  exact_mod_cast Nat.find_min' ex ⟨q, hq, hm⟩

theorem follows.dart {p : List ℕ} (hp : follows g u p v) (a : ℕ) (ha : a ∈ p) :
    a ∈ dartSet g := by
  induction p generalizing u with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact hp.1
    · exact ih hp.2.2 h

theorem distance_exists (w : nonnegative g) (h : ∃ p, follows g u p v) :
    ∃ c, exactDistance g u v c := by
  have nn : ∀ x ∈ g.edges.map WeightedEdge.weight, 0 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact w _ he
  obtain ⟨p, hp, hmin⟩ := finite_cost_minimum (fun a => (edgeAt g a).weight) nn
    (fun p (hp : follows g u p v) a ha => List.mem_map_of_mem (in_edges (hp.dart a ha))) h
  exact ⟨_, ⟨p, hp, rfl⟩, hmin⟩

theorem follows.nonneg {p : List ℕ} (hp : follows g u p v) (w : nonnegative g) :
    0 ≤ pathCost g p := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact w _ (in_edges (hp.dart _ ha))

theorem exactDistance.unique {a b : ℚ} (ha : exactDistance g u v a)
    (hb : exactDistance g u v b) : a = b := by
  obtain ⟨p, hp, ep⟩ := ha.1
  obtain ⟨q, hq, eq⟩ := hb.1
  exact le_antisymm (eq ▸ ha.2 _ hq) (ep ▸ hb.2 _ hp)

theorem exactDistance.self (w : nonnegative g) (u : ℕ) : exactDistance g u u 0 :=
  ⟨⟨[], rfl, rfl⟩, fun _ hp => hp.nonneg w⟩

theorem potential_bound {p : ℕ → ℚ}
    (hp : ∀ e ∈ g.edges, |p e.left - p e.right| ≤ e.weight)
    {q : List ℕ} (hq : follows g u q v) : p v - p u ≤ pathCost g q := by
  induction q generalizing u with
  | nil =>
    have : u = v := hq
    simp [this, pathCost]
  | cons a q ih =>
    have h := ih hq.2.2
    have hh := abs_le.mp (hp _ (in_edges hq.1))
    have step : p (source g (twin a)) - p (source g a) ≤ (edgeAt g a).weight := by
      obtain ⟨i, rfl | rfl⟩ := dart_parity a
      · unfold source
        rw [edgeAt_twin, twin_left]
        split <;> split <;> first | omega | linarith
      · unfold source
        rw [edgeAt_twin, twin_right]
        split <;> split <;> first | omega | linarith
    rw [hq.2.1] at step
    change _ ≤ (edgeAt g a).weight + pathCost g q
    linarith

theorem potential_exists (w : nonnegative g) (u : ℕ) :
    ∃ p : ℕ → ℚ, p u = 0 ∧ (∀ v c, exactDistance g u v c → p v = c) ∧
    ∀ e ∈ g.edges, |p e.left - p e.right| ≤ e.weight := by
  let reach (v : ℕ) := ∃ q, follows g u q v
  let p := fun v => if h : reach v then (distance_exists w h).choose else 0
  have hp : ∀ v, reach v → exactDistance g u v (p v) := by
    intro v h
    simpa [p, h] using (distance_exists w h).choose_spec
  have val : ∀ v c, exactDistance g u v c → p v = c := by
    intro v c hc
    obtain ⟨q, hq, _⟩ := hc.1
    exact (hp _ ⟨q, hq⟩).unique hc
  have step : ∀ a ∈ dartSet g, p (source g (twin a)) - p (source g a) ≤ (edgeAt g a).weight := by
    intro a ha
    by_cases h : reach (source g a)
    · obtain ⟨q, hq, hcost⟩ := (hp _ h).1
      have hn := hq.append (B := [a]) (z := source g (twin a)) ⟨ha, rfl, rfl⟩
      have b := (hp _ ⟨_, hn⟩).2 _ hn
      rw [← hcost]
      simp only [pathCost, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero] at b ⊢
      linarith
    · have hh : ¬ reach (source g (twin a)) := by
        rintro ⟨q, hq⟩
        exact h ⟨q ++ [twin a], hq.append ⟨twin_dart.mpr ha, rfl, by simp [follows]⟩⟩
      simpa [p, h, hh] using w _ (in_edges ha)
  refine ⟨p, val _ _ (exactDistance.self w u), val, ?_⟩
  intro e he
  obtain ⟨a, ha, hl, hr, rfl⟩ := dart_of_edge he
  have b := step a ha
  have c := step _ (twin_dart.mpr ha)
  rw [twin_twin, edgeAt_twin, hl, hr] at c
  rw [hl, hr] at b
  exact abs_le.mpr ⟨by linarith, c⟩

theorem potentials_characterize {d : MetricTable} (w : nonnegative g) :
    realizes g d ↔ ∃ p, satisfiesPotential g d p := by
  constructor
  · intro h
    choose p hp hv hs using fun i => potential_exists w (taxon g i)
    exact ⟨p, fun i _ => hp i, fun i hi j hj => hv i _ _ (h i hi j hj),
      fun i _ => hs i, fun i hi j hj => (h i hi j hj).1⟩
  · rintro ⟨p, hp, hv, hs, ht⟩ i hi j hj
    refine ⟨ht i hi j hj, fun q hq => ?_⟩
    simpa [hv i hi j hj, hp i hi] using potential_bound (hs i hi) hq

theorem terminals_subset (h : diskEmbedded g) : g.terminals.toFinset ⊆ g.vertices :=
  fun t ht => h.2.2.2.2.2.1 t (List.mem_toFinset.mp ht)

theorem terminals_le (h : diskEmbedded g) : g.terminals.length ≤ g.vertices.card := by
  rw [← List.toFinset_card_of_nodup h.2.2.2.2.1]
  exact card_le_card (terminals_subset h)

theorem degree_identity (h : validRotation g) :
    ∑ v ∈ g.vertices, (g.rotation v).length = 2 * g.edges.length := by
  calc
    _ = ∑ v ∈ g.vertices, ((dartSet g).filter (fun a => source g a = v)).card := by
        refine sum_congr rfl fun v hv => ?_
        rw [← List.toFinset_card_of_nodup (h.2 v hv).1]
        congr 1
        ext d
        simp only [List.mem_toFinset, mem_filter, (h.2 _ hv).2]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ ha => source_mem h ha)]
      exact card_range _

theorem degree_bounds (h : normalized g) :
    hiddenCount g + 2 ≤ g.terminals.length + 2 * rank g ∧
    g.edges.length + 3 ≤ 2 * g.terminals.length + 3 * rank g := by
  let T := g.terminals.toFinset
  have ht : T.card = g.terminals.length := List.toFinset_card_of_nodup h.1.1.2.2.2.2.1
  have hn := terminals_le h.1.1
  have smul_eq_mul (a b : ℕ) : a • b = a * b := by simp
  have hd : 3 * g.vertices.card ≤ 2 * g.edges.length + 2 * T.card := by
    rw [← degree_identity h.1.1.1]
    have eq : ∑ v ∈ g.vertices, (if v ∈ T then 2 else 0) = 2 * T.card := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (terminals_subset h.1.1),
        sum_const, smul_eq_mul, Nat.mul_comm]
    rw [← eq, ← sum_add_distrib, Nat.mul_comm 3, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    by_cases hvt : v ∈ T
    · have := (h.1.2.2 v hv).mpr (List.mem_toFinset.mp hvt)
      simp [this, hvt]
    · simpa [hvt] using h.2.2 v hv (fun h' => hvt (List.mem_toFinset.mpr h'))
  unfold hiddenCount rank
  omega

end
end CoopMinimumFaces
