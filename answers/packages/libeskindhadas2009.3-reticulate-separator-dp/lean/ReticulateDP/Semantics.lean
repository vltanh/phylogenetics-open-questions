import ReticulateDP.Host

namespace ReticulateDP
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

inductive EndpointPolicy where
  | degree
  | divergence
  deriving DecidableEq

structure Weights where
  codivergence : ℕ
  duplication : ℕ
  switching : ℕ
  loss : ℕ

structure EventCounts where
  codivergence : ℕ
  duplication : ℕ
  switching : ℕ
  loss : ℕ

def Weights.score (w : Weights) (c : EventCounts) : ℕ :=
  w.codivergence * c.codivergence + w.duplication * c.duplication +
  w.switching * c.switching + w.loss * c.loss

structure Model (n m p k : ℕ) where
  host : Host n m
  children : Fin p → Finset (Fin p)
  earliest : Fin p → ℕ
  latest : Fin p → ℕ
  tipImage : Fin p → Fin n
  weights : Weights
  endpointPolicy : EndpointPolicy

abbrev State (m k : ℕ) := Fin m × Fin k

def stateTime {m k : ℕ} (s : State m k) : ℕ := s.2.val + 1

abbrev Child {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :=
  {q : Fin p // q ∈ M.children v}

def ownAllowed {n m p k : ℕ} (M : Model n m p k) (v : Fin p) (s : State m k) : Prop :=
  M.earliest v ≤ stateTime s ∧ stateTime s ≤ M.latest v ∧
  live M.host s.1 (stateTime s) ∧
  (M.children v = ∅ → M.tipImage v = M.host.target s.1 ∧
    stateTime s = M.host.time (M.host.target s.1) ∧
    outEdges M.host (M.host.target s.1) = ∅)

def endpointAllowed {n m p k : ℕ} (M : Model n m p k) (s : State m k) : Prop :=
  M.endpointPolicy = .degree ∨ 2 ≤ (outEdges M.host (M.host.target s.1)).card

def forkAllowed {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (s : State m k) (cs : Child M v → State m k) : Prop :=
  ∃ first : Child M v → Fin m, Function.Injective first ∧
    ∀ q, M.host.source (first q) = M.host.target s.1 ∧
      stays M.host (first q) (cs q).1

theorem fork_degree_bound {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (s : State m k) (cs : Child M v → State m k) (h : forkAllowed M v s cs) :
    (M.children v).card ≤ (outEdges M.host (M.host.target s.1)).card := by
  obtain ⟨first, hi, hf⟩ := h
  let f : Child M v → outEdges M.host (M.host.target s.1) :=
    fun q => ⟨first q, by simp [outEdges, (hf q).1]⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply hi
    exact congrArg Subtype.val hab
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

def arcAllowed {n m p k : ℕ} (M : Model n m p k) (s t : State m k) : Prop :=
  stateTime s < stateTime t ∧
  if stateTime s = M.host.time (M.host.target s.1) then
    canFollow M.host s.1 (stateTime s) t.1
  else stays M.host s.1 t.1 ∨ (landings M.host (stateTime s) t.1).Nonempty

def localAdmissible {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (s : State m k) (cs : Child M v → State m k) : Prop :=
  ownAllowed M v s ∧
  if M.children v = ∅ then True else
    (∀ q, arcAllowed M s (cs q)) ∧
    if stateTime s = M.host.time (M.host.target s.1) then
      endpointAllowed M s ∧ forkAllowed M v s cs
    else ∃ q, stays M.host s.1 (cs q).1

def arcEvents {n m p k : ℕ} (M : Model n m p k) (s t : State m k) : EventCounts :=
  if stateTime s = M.host.time (M.host.target s.1) then
    ⟨1, 0, 0, losses M.host s.1 (stateTime s) t.1⟩
  else if stays M.host s.1 t.1 then
    ⟨0, 1, 0, losses M.host s.1 (stateTime s) t.1⟩
  else ⟨0, 1, 1, switchLoss M.host (stateTime s) t.1⟩

def rawLocalCost {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (s : State m k) (cs : Child M v → State m k) : ℕ :=
  if M.children v = ∅ then 0 else
    (∑ q : Child M v, M.weights.score (arcEvents M s (cs q))) +
    if stateTime s = M.host.time (M.host.target s.1) then
      M.weights.loss * ((outEdges M.host (M.host.target s.1)).card - (M.children v).card)
    else 0

def validAt {n m p k : ℕ} (M : Model n m p k) (a : Fin p → State m k) (v : Fin p) : Prop :=
  localAdmissible M v (a v) (fun q => a q.val)

def costAt {n m p k : ℕ} (M : Model n m p k) (a : Fin p → State m k) (v : Fin p) : ℕ :=
  rawLocalCost M v (a v) (fun q => a q.val)

def localFactor {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :
    Factor (Fin p) (State m k) where
  scope := insert v (M.children v)
  value := fun a => if validAt M a v then (costAt M a v : ℕ∞) else ⊤
  supported := by
    intro a b hab
    have hv : a v = b v := hab v (Finset.mem_insert_self _ _)
    have hc : (fun q : Child M v => a q.val) = (fun q : Child M v => b q.val) := by
      funext q
      exact hab q.val (Finset.mem_insert_of_mem q.property)
    simp only [validAt, costAt, hv, hc]
    rfl

def compile {n m p k : ℕ} (M : Model n m p k) (vertices : List (Fin p)) :
    List (Factor (Fin p) (State m k)) := vertices.map (localFactor M)

def admissible {n m p k : ℕ} (M : Model n m p k) (vertices : List (Fin p))
    (a : Fin p → State m k) : Prop := ∀ v ∈ vertices, validAt M a v

def score {n m p k : ℕ} (M : Model n m p k) (vertices : List (Fin p))
    (a : Fin p → State m k) : ℕ := (vertices.map (costAt M a)).sum

abbrev Association {n m p k : ℕ} (M : Model n m p k) (vertices : List (Fin p)) :=
  {a : Fin p → State m k // admissible M vertices a}

def sourceOptimum {n m p k : ℕ} (M : Model n m p k) (vertices : List (Fin p)) : ℕ∞ :=
  ⨅ a : Association M vertices, (score M vertices a.val : ℕ∞)

theorem local_factor_scope {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :
    (localFactor M v).scope = insert v (M.children v) := by
  rfl

theorem source_factorization {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (a : Fin p → State m k) :
    total (compile M vertices) a =
      if admissible M vertices a then (score M vertices a : ℕ∞) else ⊤ := by
  induction vertices with
  | nil => simp [compile, total, admissible, score]
  | cons v vs ih =>
    change (if validAt M a v then (costAt M a v : ℕ∞) else ⊤) +
      total (compile M vs) a = _
    rw [ih]
    have had : admissible M (v :: vs) a ↔ validAt M a v ∧ admissible M vs a := by
      simp [admissible]
    by_cases hv : validAt M a v <;> by_cases hs : admissible M vs a <;>
      simp [had, hv, hs, score]

theorem source_optimization {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) : optimum (compile M vertices) = sourceOptimum M vertices := by
  apply le_antisymm
  · apply le_iInf
    intro a
    calc
      optimum (compile M vertices) ≤ total (compile M vertices) a.val := iInf_le _ a.val
      _ = (score M vertices a.val : ℕ∞) := by rw [source_factorization, if_pos a.property]
  · apply le_iInf
    intro a
    rw [source_factorization]
    by_cases ha : admissible M vertices a
    · rw [if_pos ha]
      exact iInf_le _ (⟨a, ha⟩ : Association M vertices)
    · rw [if_neg ha]
      exact le_top

theorem source_solver_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p))
    (covers : ∀ v ∈ unionScope (compile M vertices), v ∈ order)
    (a : Fin p → State m k) :
    total (run order (compile M vertices)) a = sourceOptimum M vertices := by
  rw [complete_order_exact order (compile M vertices) covers a, source_optimization]

theorem finite_score_iff_admissible {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (a : Fin p → State m k) :
    total (compile M vertices) a ≠ ⊤ ↔ admissible M vertices a := by
  rw [source_factorization]
  by_cases h : admissible M vertices a <;> simp [h]

theorem optimal_association {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p)) [Nonempty (State m k)]
    (covers : ∀ v ∈ unionScope (compile M vertices), v ∈ order)
    (a : Fin p → State m k) (hfinite : sourceOptimum M vertices ≠ ⊤) :
    ∃ b : Association M vertices, (score M vertices b.val : ℕ∞) = sourceOptimum M vertices := by
  obtain ⟨b, hb⟩ := run_witness order (compile M vertices) a
  rw [source_solver_exact M vertices order covers a] at hb
  have hgood : admissible M vertices b := (finite_score_iff_admissible M vertices b).1
    (by rw [hb]; exact hfinite)
  refine ⟨⟨b, hgood⟩, ?_⟩
  rw [source_factorization, if_pos hgood] at hb
  exact hb

abbrev AllowedState {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :=
  {s : State m k // ownAllowed M v s}

def guardAt {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (a : Fin p → State m k) : Prop :=
  ∀ q ∈ insert v (M.children v), ownAllowed M q (a q)

def guardedFactor {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :
    Factor (Fin p) (State m k) where
  scope := insert v (M.children v)
  value := fun a => if guardAt M v a then (localFactor M v).value a else ⊤
  supported := by
    intro a b hab
    have hg : guardAt M v a ↔ guardAt M v b := by
      unfold guardAt
      constructor
      · intro h q hq; rw [← hab q hq]; exact h q hq
      · intro h q hq; rw [hab q hq]; exact h q hq
    have hv := (localFactor M v).supported a b hab
    simp only [hg, hv]

def guardedCompile {n m p k : ℕ} (M : Model n m p k) (vertices : List (Fin p)) :
    List (Factor (Fin p) (State m k)) := vertices.map (guardedFactor M)

theorem guarded_compiler_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (covers : ∀ v, v ∈ vertices) (a : Fin p → State m k) :
    total (guardedCompile M vertices) a = total (compile M vertices) a := by
  by_cases hown : ∀ v, ownAllowed M v (a v)
  · unfold total guardedCompile compile
    rw [List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v _
    have hg : guardAt M v a := fun q _ => hown q
    simp [guardedFactor, hg]
  · obtain ⟨v, hv⟩ := not_forall.mp hown
    have hvalid : ¬ validAt M a v := fun h => hv h.1
    have hguard : ¬ guardAt M v a := fun h => hv (h v (Finset.mem_insert_self _ _))
    have hc : (localFactor M v).value a = ⊤ := by simp [localFactor, hvalid]
    have hg : (guardedFactor M v).value a = ⊤ := by simp [guardedFactor, hguard]
    rw [total_top_of_mem (guardedCompile M vertices) a (guardedFactor M v)
      (List.mem_map.2 ⟨v, covers v, rfl⟩) hg]
    rw [total_top_of_mem (compile M vertices) a (localFactor M v)
      (List.mem_map.2 ⟨v, covers v, rfl⟩) hc]

theorem guarded_solver_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p)) (allVertices : ∀ v, v ∈ vertices)
    (covers : ∀ v ∈ unionScope (guardedCompile M vertices), v ∈ order)
    (a : Fin p → State m k) :
    total (run order (guardedCompile M vertices)) a = sourceOptimum M vertices := by
  rw [complete_order_exact order (guardedCompile M vertices) covers a]
  calc
    optimum (guardedCompile M vertices) = optimum (compile M vertices) := by
      apply iInf_congr; intro b; exact guarded_compiler_exact M vertices allVertices b
    _ = sourceOptimum M vertices := source_optimization M vertices

theorem fixed_time_state_injective {n m p k : ℕ} (M : Model n m p k)
    (v : Fin p) (ht : M.earliest v = M.latest v) :
    Function.Injective (fun s : AllowedState M v => s.val.1) := by
  intro a b he
  apply Subtype.ext
  apply Prod.ext he
  apply Fin.ext
  have ha₁ := a.property.1
  have ha₂ := a.property.2.1
  have hb₁ := b.property.1
  have hb₂ := b.property.2.1
  dsimp [stateTime] at ha₁ ha₂ hb₁ hb₂
  omega

theorem fixed_time_domain_bound {n m p k : ℕ} (M : Model n m p k)
    (v : Fin p) (ht : M.earliest v = M.latest v) :
    Fintype.card (AllowedState M v) ≤ m := by
  have h := Fintype.card_le_of_injective (fun s : AllowedState M v => s.val.1)
    (fixed_time_state_injective M v ht)
  simpa using h

end
end ReticulateDP
