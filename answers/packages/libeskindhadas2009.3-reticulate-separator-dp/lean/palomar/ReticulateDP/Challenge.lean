import Mathlib

namespace ReticulateDP
noncomputable section

variable {V S : Type*} [DecidableEq V]

def Supported (scope : Finset V) (f : (V → S) → ℕ∞) : Prop :=
  ∀ a b, (∀ v ∈ scope, a v = b v) → f a = f b

structure Factor (V S : Type*) [DecidableEq V] where
  scope : Finset V
  value : (V → S) → ℕ∞
  supported : Supported scope value

def total (fs : List (Factor V S)) (a : V → S) : ℕ∞ :=
  (fs.map (fun f => f.value a)).sum

def bucket (x : V) (fs : List (Factor V S)) : List (Factor V S) :=
  fs.filter (fun f => x ∈ f.scope)

def outside (x : V) (fs : List (Factor V S)) : List (Factor V S) :=
  fs.filter (fun f => x ∉ f.scope)

def unionScope (fs : List (Factor V S)) : Finset V :=
  fs.foldr (fun f s => f.scope ∪ s) ∅

def bucketScope (x : V) (fs : List (Factor V S)) : Finset V :=
  insert x (unionScope (bucket x fs))

theorem mem_unionScope (v : V) (fs : List (Factor V S)) :
    v ∈ unionScope fs ↔ ∃ f ∈ fs, v ∈ f.scope := by
  induction fs with
  | nil => simp [unionScope]
  | cons f fs ih =>
    change v ∈ f.scope ∪ unionScope fs ↔ _
    simp [ih, or_and_right, exists_or]

theorem scope_subset_union {f : Factor V S} {fs : List (Factor V S)}
    (hf : f ∈ fs) : f.scope ⊆ unionScope fs := by
  intro v hv
  exact (mem_unionScope v fs).2 ⟨f, hf, hv⟩

theorem total_supported (fs : List (Factor V S)) :
    Supported (unionScope fs) (total fs) := by
  intro a b hab
  unfold total
  congr 1
  apply List.map_congr_left
  intro f hf
  exact f.supported a b (fun v hv => hab v (scope_subset_union hf hv))

def minimise (x : V) (f : (V → S) → ℕ∞) (a : V → S) : ℕ∞ :=
  ⨅ s : S, f (Function.update a x s)

def messageValue (x : V) (fs : List (Factor V S)) : (V → S) → ℕ∞ :=
  minimise x (total (bucket x fs))

theorem message_supported (x : V) (fs : List (Factor V S)) :
    Supported ((bucketScope x fs).erase x) (messageValue x fs) := by
  intro a b hab
  apply iInf_congr
  intro s
  apply total_supported
  intro v hv
  by_cases hvx : v = x
  · subst v; simp
  · have hmem : v ∈ (bucketScope x fs).erase x := by
      simp [bucketScope, hvx, hv]
    simp [Function.update, hvx, hab v hmem]

def message (x : V) (fs : List (Factor V S)) : Factor V S where
  scope := (bucketScope x fs).erase x
  value := messageValue x fs
  supported := message_supported x fs

def eliminate (x : V) (fs : List (Factor V S)) : List (Factor V S) :=
  outside x fs ++ [message x fs]

def optimum (fs : List (Factor V S)) : ℕ∞ := ⨅ a : V → S, total fs a

def run (order : List V) (fs : List (Factor V S)) : List (Factor V S) :=
  match order with
  | [] => fs
  | x :: xs => run xs (eliminate x fs)

end
end ReticulateDP

namespace ReticulateDP
noncomputable section
attribute [local instance] Classical.propDecidable

structure Host (n m : ℕ) where
  source : Fin m → Fin n
  target : Fin m → Fin n
  time : Fin n → ℕ

inductive Walk {n m : ℕ} (H : Host n m) : Fin n → Fin n → Type where
  | nil (v : Fin n) : Walk H v v
  | cons (e : Fin m) {v : Fin n} : Walk H (H.target e) v → Walk H (H.source e) v

def Walk.length {n m : ℕ} {H : Host n m} {u v : Fin n} : Walk H u v → ℕ
  | .nil _ => 0
  | .cons _ w => w.length + 1

def Reach {n m : ℕ} (H : Host n m) (u v : Fin n) : Prop := Nonempty (Walk H u v)

def HasLength {n m : ℕ} (H : Host n m) (u v : Fin n) (k : ℕ) : Prop :=
  ∃ w : Walk H u v, w.length = k

def distance {n m : ℕ} (H : Host n m) (u v : Fin n) : ℕ :=
  if h : ∃ k, HasLength H u v k then Nat.find h else 0

def outEdges {n m : ℕ} (H : Host n m) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => H.source e = v)

def live {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ) : Prop :=
  H.time (H.source e) < t ∧ t ≤ H.time (H.target e)

def stays {n m : ℕ} (H : Host n m) (e f : Fin m) : Prop :=
  e = f ∨ Reach H (H.target e) (H.source f)

def canFollow {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ) (f : Fin m) : Prop :=
  if t = H.time (H.target e) then Reach H (H.target e) (H.source f) else stays H e f

def losses {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ) (f : Fin m) : ℕ :=
  if t = H.time (H.target e) then distance H (H.target e) (H.source f)
  else if e = f then 0 else distance H (H.target e) (H.source f) + 1

def landings {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun e => live H e t ∧ canFollow H e t f)

def landingLosses {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m) : Finset ℕ :=
  (landings H t f).image (fun e => losses H e t f)

def switchLoss {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m) : ℕ :=
  if h : (landingLosses H t f).Nonempty then (landingLosses H t f).min' h else 0

end
end ReticulateDP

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

end
end ReticulateDP

namespace ReticulateDP
namespace ScopeBounds

variable {V : Type*} [DecidableEq V]

def family (children : V → Finset V) (p : V) : Finset V := insert p (children p)

def scopeUnion : List (Finset V) → Finset V
  | [] => ∅
  | s :: ss => s ∪ scopeUnion ss

def scopeBag (x : V) (ss : List (Finset V)) : Finset V :=
  insert x (scopeUnion (ss.filter (fun s => x ∈ s)))

def scopeStep (x : V) (ss : List (Finset V)) : List (Finset V) :=
  ss.filter (fun s => x ∉ s) ++ [(scopeBag x ss).erase x]

def Controlled (R A : Finset V) (children : V → Finset V)
    (ss : List (Finset V)) : Prop :=
  ∀ s ∈ ss, s ⊆ R ∨ ∃ p ∈ A, s ⊆ R ∪ (family children p ∩ A)

def UniqueParents (R : Finset V) (children : V → Finset V) : Prop :=
  ∀ x, x ∉ R → ∀ p q, x ∈ children p → x ∈ children q → p = q

def NoLoops (children : V → Finset V) : Prop := ∀ p, p ∉ children p

section FiniteSchedule

variable {n : ℕ}

/-- Reticulations are retained throughout; other vertices are removed in
decreasing topological index. -/
def active (R : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  R ∪ Finset.univ.filter (fun v => v.val < k)

def runPrefix (R : Finset (Fin n)) : (k : ℕ) → k ≤ n →
    List (Finset (Fin n)) → List (Finset (Fin n))
  | 0, _, ss => ss
  | k+1, hk, ss =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    runPrefix R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (if x ∈ R then ss else scopeStep x ss)

def prefixBuckets (R : Finset (Fin n)) : (k : ℕ) → k ≤ n →
    List (Finset (Fin n)) → List ℕ
  | 0, _, _ => []
  | k+1, hk, ss =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    if x ∈ R then prefixBuckets R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) ss
    else (scopeBag x ss).card :: prefixBuckets R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (scopeStep x ss)

end FiniteSchedule
end ScopeBounds
end ReticulateDP

namespace ReticulateDP
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V S : Type*} [DecidableEq V]

def factorScopes (fs : List (Factor V S)) : List (Finset V) := fs.map Factor.scope

def runNonretic {n : ℕ} (R : Finset (Fin n)) : (k : ℕ) → k ≤ n →
    List (Factor (Fin n) S) → List (Factor (Fin n) S)
  | 0, _, fs => fs
  | k+1, hk, fs =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    runNonretic R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (if x ∈ R then fs else eliminate x fs)

def parentSet {n : ℕ} (children : Fin n → Finset (Fin n)) (q : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun p => q ∈ children p)

def reticulations {n : ℕ} (children : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => 2 ≤ (parentSet children q).card)

end
end ReticulateDP

namespace ReticulateDP
noncomputable section

variable {V S : Type*} [DecidableEq V]

def bucketSizes : List V → List (Factor V S) → List ℕ
  | [], _ => []
  | x :: xs, fs => (bucketScope x fs).card :: bucketSizes xs (eliminate x fs)

def nonReticOrder {n : ℕ} (R : Finset (Fin n)) : (k : ℕ) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k+1, hk =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    if x ∈ R then nonReticOrder R k (Nat.le_of_lt (Nat.lt_of_succ_le hk))
    else x :: nonReticOrder R k (Nat.le_of_lt (Nat.lt_of_succ_le hk))

def fullOrder {n : ℕ} (R : Finset (Fin n)) : List (Fin n) :=
  nonReticOrder R n (le_refl n) ++ R.toList

end
end ReticulateDP

namespace ReticulateDP
noncomputable section

variable {V S : Type*} [DecidableEq V]

def DomainGuard (allowed : V → S → Prop) (f : Factor V S) : Prop :=
  ∀ a v, v ∈ f.scope → ¬ allowed v (a v) → f.value a = ⊤

end
end ReticulateDP

namespace ReticulateDPChallenge
open ReticulateDP ReticulateDP.ScopeBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V S : Type*} [DecidableEq V] {n : ℕ}

theorem distance_spec {n m : ℕ} (H : Host n m) (u v : Fin n) (h : Reach H u v) :
    (∃ w : Walk H u v, w.length = distance H u v) ∧
    ∀ w : Walk H u v, distance H u v ≤ w.length := by
  sorry

theorem switch_loss_spec {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m)
    (h : (landings H t f).Nonempty) :
    (∃ e ∈ landings H t f, losses H e t f = switchLoss H t f) ∧
    ∀ e ∈ landings H t f, switchLoss H t f ≤ losses H e t f := by
  sorry

theorem endpoint_losses {n m : ℕ} (H : Host n m) (e f : Fin m) :
    losses H e (H.time (H.target e)) f = distance H (H.target e) (H.source f) := by
  sorry

theorem interior_same_losses {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ)
    (h : t ≠ H.time (H.target e)) : losses H e t e = 0 := by
  sorry

theorem fork_degree_bound {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (s : State m k) (cs : Child M v → State m k) (h : forkAllowed M v s cs) :
    (M.children v).card ≤ (outEdges M.host (M.host.target s.1)).card := by
  sorry

theorem local_factor_scope {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :
    (localFactor M v).scope = insert v (M.children v) := by
  sorry

theorem source_factorization {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (a : Fin p → State m k) :
    total (compile M vertices) a =
      if admissible M vertices a then (score M vertices a : ℕ∞) else ⊤ := by
  sorry

theorem finite_score_iff_admissible {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (a : Fin p → State m k) :
    total (compile M vertices) a ≠ ⊤ ↔ admissible M vertices a := by
  sorry

theorem guarded_compiler_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (covers : ∀ v, v ∈ vertices) (a : Fin p → State m k) :
    total (guardedCompile M vertices) a = total (compile M vertices) a := by
  sorry

theorem compiler_pruned_message {n m p k : ℕ} (M : Model n m p k)
    (vertices «prefix» : List (Fin p)) (hall : ∀ v, v ∈ vertices)
    (x : Fin p) (hfresh : x ∉ «prefix») (a : Fin p → State m k) :
    (message x (run «prefix» (guardedCompile M vertices))).value a =
      ⨅ s : AllowedState M x,
        total (bucket x (run «prefix» (guardedCompile M vertices)))
          (Function.update a x s.val) := by
  sorry

theorem compiler_pruned_support {n m p k : ℕ} (M : Model n m p k)
    (vertices «prefix» : List (Fin p)) :
    ∀ f ∈ run «prefix» (guardedCompile M vertices),
      DomainGuard (ownAllowed M) f := by
  sorry

theorem empty_domain_infeasible {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (hall : ∀ v, v ∈ vertices)
    (x : Fin p) (hnone : ∀ s : State m k, ¬ ownAllowed M x s) :
    sourceOptimum M vertices = ⊤ := by
  sorry

theorem step_exact (x : V) (fs : List (Factor V S)) (a : V → S) :
    total (eliminate x fs) a = minimise x (total fs) a := by
  sorry

theorem run_optimum (order : List V) (fs : List (Factor V S)) :
    optimum (run order fs) = optimum fs := by
  sorry

theorem complete_order_exact (order : List V) (fs : List (Factor V S))
    (covers : ∀ v ∈ unionScope fs, v ∈ order) (a : V → S) :
    total (run order fs) a = optimum fs := by
  sorry

theorem run_witness [Nonempty S] (order : List V) (fs : List (Factor V S)) (a : V → S) :
    ∃ b, total fs b = total (run order fs) a := by
  sorry

theorem source_optimization {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) : optimum (compile M vertices) = sourceOptimum M vertices := by
  sorry

theorem guarded_solver_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p)) (allVertices : ∀ v, v ∈ vertices)
    (covers : ∀ v ∈ unionScope (guardedCompile M vertices), v ∈ order)
    (a : Fin p → State m k) :
    total (run order (guardedCompile M vertices)) a = sourceOptimum M vertices := by
  sorry

theorem optimal_association {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p)) [Nonempty (State m k)]
    (covers : ∀ v ∈ unionScope (compile M vertices), v ∈ order)
    (a : Fin p → State m k) (hfinite : sourceOptimum M vertices ≠ ⊤) :
    ∃ b : Association M vertices, (score M vertices b.val : ℕ∞) = sourceOptimum M vertices := by
  sorry

theorem controlled_step {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x : V}
    (hR : R ⊆ A) (hc : Controlled R A children ss)
    (hx : x ∈ A) (hxR : x ∉ R) (hu : UniqueParents R children)
    (hn : NoLoops children)
    (hparent : ∀ p, x ∈ children p → p ∈ A)
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R) :
    Controlled R (A.erase x) children (scopeStep x ss) := by
  sorry

theorem prefix_correct (children : Fin n → Finset (Fin n))
    (R : Finset (Fin n)) (d : ℕ)
    (horder : ∀ p q, q ∈ children p → p.val < q.val)
    (hu : UniqueParents R children) (hd : ∀ p, (children p).card ≤ d)
    (k : ℕ) (hk : k ≤ n) (ss : List (Finset (Fin n)))
    (hc : Controlled R (active R k) children ss) :
    Controlled R R children (runPrefix R k hk ss) ∧
      ∀ b ∈ prefixBuckets R k hk ss, b ≤ R.card + d + 1 := by
  sorry

theorem elimination_scope_bridge (x : V) (fs : List (Factor V S)) :
    factorScopes (eliminate x fs) = ScopeBounds.scopeStep x (factorScopes fs) := by
  sorry

theorem nonretic_scope_bridge {n : ℕ} (R : Finset (Fin n))
    (k : ℕ) (hk : k ≤ n) (fs : List (Factor (Fin n) S)) :
    factorScopes (runNonretic R k hk fs) =
      ScopeBounds.runPrefix R k hk (factorScopes fs) := by
  sorry

theorem nonretic_unique_parent {n : ℕ} (children : Fin n → Finset (Fin n)) :
    ScopeBounds.UniqueParents (reticulations children) children := by
  sorry

theorem guarded_compiler_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    (∀ b ∈ ScopeBounds.prefixBuckets (reticulations M.children) p (le_refl p)
      (factorScopes (guardedCompile M vertices)), b ≤ (reticulations M.children).card + d + 1) ∧
    (∀ f ∈ runNonretic (reticulations M.children) p (le_refl p) (guardedCompile M vertices),
      f.scope ⊆ reticulations M.children) := by
  sorry

theorem boundary_schedule_bound (R : Finset V) (xs : List V) (fs : List (Factor V S))
    (hx : ∀ x ∈ xs, x ∈ R) (hf : ∀ f ∈ fs, f.scope ⊆ R) :
    ∀ b ∈ bucketSizes xs fs, b ≤ R.card := by
  sorry

theorem full_order_covers {n : ℕ} (R : Finset (Fin n)) (v : Fin n) : v ∈ fullOrder R := by
  sorry

theorem full_schedule_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    ∀ b ∈ bucketSizes (fullOrder (reticulations M.children)) (guardedCompile M vertices),
      b ≤ (reticulations M.children).card + d + 1 := by
  sorry

theorem full_schedule_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (allVertices : ∀ v, v ∈ vertices)
    (a : Fin p → State m k) :
    total (run (fullOrder (reticulations M.children)) (guardedCompile M vertices)) a =
      sourceOptimum M vertices := by
  sorry

theorem state_cardinality (m k : ℕ) : Fintype.card (State m k) = m * k := by
  sorry

theorem scope_table_cardinality {v : ℕ} (m k : ℕ) (scope : Finset (Fin v)) :
    Fintype.card (scope → State m k) = (m * k) ^ scope.card := by
  sorry

theorem pruned_table_cardinality {n m p k : ℕ} (M : Model n m p k)
    (scope : Finset (Fin p)) :
    Fintype.card ((v : scope) → AllowedState M v.val) =
      ∏ v : scope, Fintype.card (AllowedState M v.val) := by
  sorry

theorem pruned_table_bound {n m p k : ℕ} (M : Model n m p k)
    (scope : Finset (Fin p)) (D : ℕ)
    (hD : ∀ v, Fintype.card (AllowedState M v) ≤ D) :
    Fintype.card ((v : scope) → AllowedState M v.val) ≤ D ^ scope.card := by
  sorry

theorem fixed_time_domain_bound {n m p k : ℕ} (M : Model n m p k)
    (v : Fin p) (ht : M.earliest v = M.latest v) :
    Fintype.card (AllowedState M v) ≤ m := by
  sorry

end
end ReticulateDPChallenge
