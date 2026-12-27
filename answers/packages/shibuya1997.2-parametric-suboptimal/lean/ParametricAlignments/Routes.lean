module

public import ParametricAlignments.Geometry

public section

open scoped BigOperators
open ParametricAlignmentsChallenge

namespace ParametricAlignments

theorem path_cost_composes {n d : ℕ} {Label : Type} (initial rest : Path n d Label) (v : Point d) :
    pathCost (initial ++ rest) v = pathCost initial v + pathCost rest v := by
  simp only [pathCost, eval, pathForm, List.map_append, List.sum_append, add_mul,
    Finset.sum_add_distrib]
  ring

private theorem path_cost_single {n d : ℕ} {Label : Type} (e : Edge n d Label) (v : Point d) :
    pathCost [e] v = eval e.cost v := by
  simp [pathCost, pathForm, eval]

private theorem length_walk_le {n d : ℕ} {L : Type} (graph : DAG n d L)
    (u v : Fin n) (p : Path n d L) (hp : walks graph u v p) :
    u.val + p.length ≤ v.val := by
  induction p generalizing u with
  | nil =>
    have h : u = v := hp
    subst u
    simp
  | cons e es ih =>
    rcases hp with ⟨he, hs, hp⟩
    have hstep := graph.forward e he
    have htail := ih e.target hp
    simp only [List.length_cons, ← hs]
    omega

private theorem edge_mem_of_walk {n d : ℕ} {L : Type} (graph : DAG n d L)
    (u v : Fin n) (p : Path n d L) (hp : walks graph u v p) :
    ∀ e ∈ p, e ∈ graph.edges := by
  induction p generalizing u with
  | nil => simp
  | cons e es ih =>
    rcases hp with ⟨he, _, hp⟩
    intro edge hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact he
    · exact ih e.target hp edge ht

private theorem walks_append {n d : ℕ} {L : Type} (graph : DAG n d L)
    (u w : Fin n) (p q : Path n d L) :
    walks graph u w (p ++ q) ↔ ∃ v, walks graph u v p ∧ walks graph v w q := by
  induction p generalizing u with
  | nil =>
    simp only [List.nil_append, walks]
    constructor
    · exact fun h => ⟨u, rfl, h⟩
    · rintro ⟨v, rfl, h⟩
      exact h
  | cons e es ih =>
    simp only [List.cons_append, walks]
    constructor
    · rintro ⟨he, hs, htail⟩
      obtain ⟨v, hpre, hpost⟩ := (ih e.target).mp htail
      exact ⟨v, ⟨he, hs, hpre⟩, hpost⟩
    · rintro ⟨v, ⟨he, hs, hpre⟩, hpost⟩
      exact ⟨he, hs, (ih e.target).mpr ⟨v, hpre, hpost⟩⟩

private def listsUpTo {E : Type} (edges : List E) : ℕ → List (List E)
  | 0 => [[]]
  | k+1 => [] :: edges.flatMap (fun e => (listsUpTo edges k).map (e :: ·))

private theorem mem_lists_up_to {E : Type} (edges : List E) (k : ℕ) (p : List E)
    (hLength : p.length ≤ k) (hEdges : ∀ e ∈ p, e ∈ edges) : p ∈ listsUpTo edges k := by
  induction k generalizing p with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hp, listsUpTo]
  | succ k ih =>
    cases p with
    | nil => simp [listsUpTo]
    | cons e es =>
      rw [listsUpTo]
      refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨e, hEdges e (by simp), ?_⟩))
      apply List.mem_map.mpr
      refine ⟨es, ih es (by simpa using hLength) (fun a ha => hEdges a (by simp [ha])), rfl⟩

private theorem minimum_exists {n d : ℕ} {L : Type} (graph : DAG n d L)
    (u v : Fin n) (x : Point d) (reachable : ∃ p, walks graph u v p) :
    ∃ value, isMinimum graph u v x value := by
  classical
  let pool := ((listsUpTo graph.edges n).toFinset.filter (walks graph u v)).image
    (fun p => pathCost p x)
  have hmem (value : ℝ) : value ∈ pool ↔ ∃ p, walks graph u v p ∧ pathCost p x = value := by
    simp only [pool, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hlen := length_walk_le graph u v p hp
      refine ⟨p, ⟨mem_lists_up_to _ _ _ (by omega) (edge_mem_of_walk graph u v p hp), hp⟩, rfl⟩
  obtain ⟨p, hp⟩ := reachable
  have hn : pool.Nonempty := ⟨pathCost p x, (hmem _).mpr ⟨p, hp, rfl⟩⟩
  refine ⟨pool.min' hn, (hmem _).mp (Finset.min'_mem _ _), ?_⟩
  intro value hvalue
  exact Finset.min'_le _ _ ((hmem _).mpr hvalue)

theorem exact_prefix_witness {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (opt : Point d → ℝ) (cells : List (Cell d))
    (hDiagram : certified domain opt cells) (slack : Form d) (multiplier : ℝ)
    (endpoint : Fin n) (initial : Path n d Label)
    (_hInitial : walks graph graph.start endpoint initial) :
    qualifyingCompletion graph domain (limit opt multiplier slack) endpoint initial ↔
      ∃ v, witness cells v ∧ ∃ suffix,
        isMinimum graph endpoint graph.finish v suffix ∧
          pathCost initial v + suffix ≤ limit opt multiplier slack v := by
  constructor
  · rintro ⟨θ, hθ, rest, hwalk, hqual⟩
    obtain ⟨v, hv, hcost⟩ := (threshold_witness_for_path domain opt cells hDiagram
      (pathForm (initial ++ rest)) slack multiplier).mp ⟨θ, hθ, hqual⟩
    obtain ⟨value, hmin⟩ := minimum_exists graph endpoint graph.finish v ⟨rest, hwalk⟩
    have hr : value ≤ pathCost rest v := hmin.2 ⟨rest, hwalk, rfl⟩
    change pathCost (initial ++ rest) v ≤ _ at hcost
    rw [path_cost_composes] at hcost
    exact ⟨v, hv, value, hmin, (add_le_add_right hr _).trans hcost⟩
  · rintro ⟨v, hv, value, hmin, hcost⟩
    obtain ⟨rest, hr, he⟩ := hmin.1
    exact ⟨v, hDiagram.2.1 v hv, rest, hr, by rwa [path_cost_composes, he]⟩

theorem witness_cannot_revive {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (point : Point d) (cutoff : ℝ) (edge : Edge n d Label) (initial : Path n d Label)
    (current following : ℝ) (hEdge : edge ∈ graph.edges)
    (hCurrent : isMinimum graph edge.source graph.finish point current)
    (hFollowing : isMinimum graph edge.target graph.finish point following)
    (qualifies : pathCost (initial ++ [edge]) point + following ≤ cutoff) :
    pathCost initial point + current ≤ cutoff := by
  obtain ⟨rest, hwalk, hcost⟩ := hFollowing.1
  have hhead : walks graph edge.source graph.finish (edge :: rest) := ⟨hEdge, rfl, hwalk⟩
  have hle := hCurrent.2 ⟨edge :: rest, hhead, rfl⟩
  change current ≤ pathCost ([edge] ++ rest) point at hle
  rw [path_cost_composes, hcost] at hle
  rw [path_cost_composes] at qualifies
  linarith

theorem edge_label_has_witness {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (opt : Point d → ℝ) (cells : List (Cell d))
    (hDiagram : certified domain opt cells) (slack : Form d) (multiplier : ℝ) (label : Label) :
    possibleLabel graph domain (limit opt multiplier slack) label ↔
      ∃ v, witness cells v ∧ ∃ e ∈ graph.edges, e.label = some label ∧ ∃ head tail,
        isMinimum graph graph.start e.source v head ∧ isMinimum graph e.target graph.finish v tail ∧
        head + eval e.cost v + tail ≤ limit opt multiplier slack v := by
  constructor
  · rintro ⟨θ, hθ, path, hWalk, hcost, e, he, hlabel⟩
    obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem he
    obtain ⟨u, hhead, hedge, hs, htail⟩ := (walks_append graph _ _ _ _).mp hWalk
    subst u
    obtain ⟨v, hv, hval⟩ := (threshold_witness_for_path domain opt cells hDiagram
      (pathForm (a ++ e :: b)) slack multiplier).mp ⟨θ, hθ, hcost⟩
    obtain ⟨head, hh⟩ := minimum_exists graph graph.start e.source v ⟨a, hhead⟩
    obtain ⟨tail, ht⟩ := minimum_exists graph e.target graph.finish v ⟨b, htail⟩
    have h1 : head ≤ pathCost a v := hh.2 ⟨a, hhead, rfl⟩
    have h2 : tail ≤ pathCost b v := ht.2 ⟨b, htail, rfl⟩
    change pathCost (a ++ ([e] ++ b)) v ≤ _ at hval
    rw [path_cost_composes, path_cost_composes, path_cost_single] at hval
    exact ⟨v, hv, e, hedge, hlabel, head, tail, hh, ht, by linarith⟩
  · rintro ⟨v, hv, e, he, hl, head, tail, hh, ht, hval⟩
    obtain ⟨a, ha, hca⟩ := hh.1
    obtain ⟨b, hb, hcb⟩ := ht.1
    refine ⟨v, hDiagram.2.1 v hv, a ++ e :: b,
      (walks_append graph _ _ _ _).mpr ⟨e.source, ha, he, rfl, hb⟩, ?_, e, by simp, hl⟩
    change pathCost (a ++ ([e] ++ b)) v ≤ _
    rw [path_cost_composes, path_cost_composes, path_cost_single, hca, hcb]
    linarith

theorem label_avoidance_has_witness {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (opt : Point d → ℝ) (cells : List (Cell d))
    (hDiagram : certified domain opt cells) (slack : Form d) (multiplier : ℝ) (label : Label) :
    (∃ θ ∈ domain, ∃ path, walks graph graph.start graph.finish path ∧ omitsLabel label path ∧
      pathCost path θ ≤ limit opt multiplier slack θ) ↔
    (∃ v, witness cells v ∧ ∃ path, walks graph graph.start graph.finish path ∧ omitsLabel label path ∧
      pathCost path v ≤ limit opt multiplier slack v) := by
  constructor
  · rintro ⟨θ, hθ, path, hw, ho, hval⟩
    obtain ⟨v, hv, hcost⟩ := (threshold_witness_for_path domain opt cells hDiagram
      (pathForm path) slack multiplier).mp ⟨θ, hθ, hval⟩
    exact ⟨v, hv, path, hw, ho, hcost⟩
  · rintro ⟨v, hv, path, hw, ho, hcost⟩
    exact ⟨v, hDiagram.2.1 v hv, path, hw, ho, hcost⟩

private theorem counter_from_total {n : ℕ} (reference used : List (Fin n × Fin n))
    (cap count terminal : ℕ) :
    advancesCounter reference cap count used terminal ↔
      count + departures reference used = terminal ∧ terminal ≤ cap := by
  induction used generalizing count with
  | nil => simp [advancesCounter, departures]
  | cons e es ih =>
    cases h : departure reference e <;>
      simp [advancesCounter, departures, ih, h] <;> omega

theorem departure_layer_matches_class {n : ℕ} (reference used : List (Fin n × Fin n)) (i : ℕ) :
    advancesCounter reference i 0 used i ↔ departures reference used = i := by
  simp [counter_from_total]

end ParametricAlignments
