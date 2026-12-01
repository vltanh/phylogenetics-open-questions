module
public import Multiplicity
@[expose] public section
namespace MultisetReconstruction
open NetworkDistances
variable {V : Type*} [DecidableEq V]

def marked (u v a b : V) := (a=u ∧ b=v) ∨ (a=v ∧ b=u)
instance (u v a b : V) : Decidable (marked u v a b) := by unfold marked; infer_instance

def subdivide (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj
    | some a,some b => G.Adj a b ∧ ¬ marked u v a b
    | some a,none | none,some a => a=u ∨ a=v
    | none,none => False
  symm.symm := by
    rintro (_|a) (_|b) h <;> try exact h
    exact ⟨G.adj_symm h.1,by unfold marked at *; tauto⟩
  loopless.irrefl := by rintro (_|a); exact id; exact fun h => G.loopless.irrefl _ h.1

def expanded (u v s : V) : List V → List (Option V)
  | [] => []
  | a::l => if marked u v s a then none::some a::expanded u v a l
            else some a::expanded u v a l

theorem expanded_some (u v s x : V) (l : List V) :
    some x ∈ expanded u v s l ↔ x∈l := by
  induction l generalizing s with
  | nil => simp [expanded]
  | cons a l ih => by_cases h : marked u v s a <;> simp [expanded,h,ih]

theorem expanded_omit (u v s : V) (l : List V) (omitNode : u∉s::l ∨ v∉s::l) :
    none ∉ expanded u v s l := by
  induction l generalizing s with
  | nil => simp [expanded]
  | cons a l ih =>
    have no : ¬ marked u v s a := by
      simp only [List.mem_cons,not_or] at omitNode
      unfold marked
      grind
    have rest : u∉a::l ∨ v∉a::l := by
      rcases omitNode with h|h
      · exact Or.inl (fun e=>h (List.mem_cons_of_mem _ e))
      · exact Or.inr (fun e=>h (List.mem_cons_of_mem _ e))
    simp [expanded,no,ih a rest]

theorem expand_route (G : SimpleGraph V) (u v : V) {s t l} (p : Route G s l t) :
    Route (subdivide G u v) (some s) (expanded u v s l) (some t) := by
  induction p with
  | nil => exact .nil _
  | @step s a t l edge tail fresh ih =>
    by_cases m : marked u v s a
    · simp only [expanded,m,ite_true]
      have ends : (s=u ∨ s=v) ∧ (a=u ∨ a=v) := by unfold marked at m; tauto
      have absent : u∉a::l ∨ v∉a::l := by rcases ends.1 with rfl|rfl <;> tauto
      apply Route.step (v:=none) ends.1
      · apply Route.step ends.2 ih
        simp [expanded_omit u v a l absent]
      · simpa [expanded_some] using fresh
    · simp only [expanded,m,ite_false]
      apply Route.step (G:=subdivide G u v) (u:=some s) (v:=some a) ⟨edge,m⟩ ih
      simpa [expanded_some] using fresh

theorem erase_expanded (u v s : V) (l : List V) :
    (expanded u v s l).filterMap id = l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => by_cases h : marked u v s a <;> simp [expanded,h] <;> exact ih a

/-- A simple path between original vertices has a unique contraction. -/
theorem contract_route (G : SimpleGraph V) (u v : V) (uv : G.Adj u v)
    (s t : V) (l : List (Option V)) (p : Route (subdivide G u v) (some s) l (some t)) :
    ∃ k, expanded u v s k = l ∧ Route G s k t := by
  cases l with
  | nil => cases p; exact ⟨[],rfl,.nil _⟩
  | cons a l =>
    cases p with
    | step e tail fresh =>
      cases a with
      | some a =>
        have edge : G.Adj s a ∧ ¬ marked u v s a := e
        obtain ⟨k,hk,orig⟩ := contract_route G u v uv a t l tail
        refine ⟨a::k,by simp [expanded,edge.2,hk],.step edge.1 orig ?_⟩
        rw [← hk] at fresh
        simpa [expanded_some] using fresh
      | none =>
        cases l with
        | nil => cases tail
        | cons b l =>
          cases tail with
          | step eb part _ =>
            cases b with
            | none => exact False.elim eb
            | some b =>
              have sEnd : s=u ∨ s=v := e
              have bEnd : b=u ∨ b=v := eb
              have ne : s≠b := by intro eq; subst b; simp at fresh
              have m : marked u v s b := by unfold marked; grind
              have edge : G.Adj s b := by
                rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                · exact uv
                · exact G.adj_symm uv
              obtain ⟨k,hk,orig⟩ := contract_route G u v uv b t l part
              refine ⟨b::k,by simp [expanded,m,hk],.step edge orig ?_⟩
              rw [← hk] at fresh
              simpa [expanded_some] using fresh
termination_by l.length

noncomputable def subdivisionEquiv (G : SimpleGraph V) (u v : V) (uv : G.Adj u v) (s t : V) :
    Paths G s t ≃ Paths (subdivide G u v) (some s) (some t) := by
  let f (p : Paths G s t) : Paths (subdivide G u v) (some s) (some t) :=
    ⟨expanded u v s p.val,expand_route _ _ _ p.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    have eq := congrArg (fun x : Paths (subdivide G u v) (some s) (some t) => x.val.filterMap id) h
    simpa only [f,erase_expanded] using eq
  · rintro ⟨l,p⟩
    obtain ⟨k,hk,h⟩ := contract_route G u v uv s t l p
    exact ⟨⟨k,h⟩,Subtype.ext hk⟩

theorem count_subdivide (G : SimpleGraph V) (u v : V) (uv : G.Adj u v) (s t : V) :
    Nat.card (Paths (subdivide G u v) (some s) (some t)) = Nat.card (Paths G s t) :=
  (Nat.card_congr (subdivisionEquiv G u v uv s t)).symm

end MultisetReconstruction
