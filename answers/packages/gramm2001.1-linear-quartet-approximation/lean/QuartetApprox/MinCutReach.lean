module
public import QuartetApprox.MinCutFlow
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A reverse simple path in the actual residual network. -/
inductive ResidualPath (c : Capacity α) (f : Assignment α) (s : α) : α → List α → Prop
  | source : ResidualPath c f s s [s]
  | extend {x y : α} {p : List α} : ResidualPath c f s x p → y∉p →
      0<residual c f x y → ResidualPath c f s y (y::p)

abbrev SearchState (α : Type*) := α → Option (List α)

def seen (state : SearchState α) : Finset α := Finset.univ.filter (fun x => (state x).isSome)

def initial (s : α) : SearchState α := fun x => if x=s then some [s] else none

def eligible (c : Capacity α) (f : Assignment α) (state : SearchState α) (e : α × α) : Bool :=
  (state e.1).isSome && (state e.2).isNone && decide (0<residual c f e.1 e.2)

/-- Scan the explicitly supplied vertex list twice; no path enumeration is used. -/
def nextEdge (vertices : List α) (c : Capacity α) (f : Assignment α) (state : SearchState α) : Option (α × α) :=
  (vertices.flatMap (fun x => vertices.map (fun y => (x,y)))).find? (eligible c f state)

def advance (state : SearchState α) (x y : α) : SearchState α :=
  Function.update state y (some (y::(state x).getD []))

def residualSearch (vertices : List α) (c : Capacity α) (f : Assignment α) : Nat → SearchState α → SearchState α
  | 0,state => state
  | fuel+1,state => match nextEdge vertices c f state with
    | none => state
    | some (x,y) => residualSearch vertices c f fuel (advance state x y)

/-- Every saved path is genuine, its earlier vertices remain saved, and the
source is present. These are separate, checkable search invariants. -/
def GoodSearch (c : Capacity α) (f : Assignment α) (s : α) (state : SearchState α) : Prop :=
  (∀ x p, state x=some p → ResidualPath c f s x p) ∧
  (∀ x p, state x=some p → ∀ y∈p, state y≠none) ∧ state s≠none

theorem initial_good (c : Capacity α) (f : Assignment α) (s : α) : GoodSearch c f s (initial s) := by
  constructor
  · intro x p hp
    by_cases hx : x=s
    · subst x
      have he : p=[s] := by simpa [initial] using hp.symm
      subst p
      exact .source
    · simp [initial,hx] at hp
  constructor
  · intro x p hp y hy
    by_cases hx : x=s
    · subst x
      have he : p=[s] := by simpa [initial] using hp.symm
      subst p
      have hy' : y=s := by simpa using hy
      subst y
      simp [initial]
    · simp [initial,hx] at hp
  · simp [initial]

theorem seen_advance (state : SearchState α) (x y : α) :
    seen (advance state x y)=insert y (seen state) := by
  ext z
  by_cases hz : z=y <;> simp [seen,advance,Function.update,hz]

theorem nextEdge_properties (vertices : List α) (c : Capacity α) (f : Assignment α)
    (state : SearchState α) (x y : α) (h : nextEdge vertices c f state=some (x,y)) :
    (state x).isSome=true ∧ state y=none ∧ 0<residual c f x y := by
  have hp := List.find?_some h
  simpa [eligible,Option.isNone_iff_eq_none,and_assoc] using hp

theorem advance_good (vertices : List α) (c : Capacity α) (f : Assignment α) (s : α)
    (state : SearchState α) (x y : α) (good : GoodSearch c f s state)
    (next : nextEdge vertices c f state=some (x,y)) : GoodSearch c f s (advance state x y) := by
  obtain ⟨hx,hy,hres⟩ := nextEdge_properties vertices c f state x y next
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hx
  have hpath := good.1 x p hp
  have fresh : y∉p := by
    intro hym
    exact good.2.1 x p hp y hym hy
  have survives (z : α) (hz : state z≠none) : advance state x y z≠none := by
    by_cases hzy : z=y <;> simp [advance,Function.update,hzy,hz]
  constructor
  · intro z q hq
    by_cases hzy : z=y
    · subst z
      have he : q=y::p := by simpa [advance,hp] using hq.symm
      subst q
      exact .extend hpath fresh hres
    · have hold : state z=some q := by simpa [advance,Function.update,hzy] using hq
      exact good.1 z q hold
  constructor
  · intro z q hq w hw
    by_cases hzy : z=y
    · subst z
      have he : q=y::p := by simpa [advance,hp] using hq.symm
      subst q
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [advance]
      · exact survives w (good.2.1 x p hp w hw)
    · have hold : state z=some q := by simpa [advance,Function.update,hzy] using hq
      exact survives w (good.2.1 z q hold w hw)
  · exact survives s good.2.2

/-- At most one new vertex is added per scan, and every successful scan adds one. -/
theorem advance_card (vertices : List α) (c : Capacity α) (f : Assignment α)
    (state : SearchState α) (x y : α) (next : nextEdge vertices c f state=some (x,y)) :
    (seen (advance state x y)).card=(seen state).card+1 := by
  have hy := (nextEdge_properties vertices c f state x y next).2.1
  rw [seen_advance,Finset.card_insert_of_notMem]
  simp [seen,hy]

/-- With a full vertex list, a failed scan is exactly residual closure. -/
theorem next_none_closed (vertices : List α) (all : ∀ x, x∈vertices)
    (c : Capacity α) (f : Assignment α) (state : SearchState α)
    (hnone : nextEdge vertices c f state=none) :
    ∀ x∈seen state, ∀ y∉seen state, residual c f x y≤0 := by
  intro x hx y hy
  have hh := List.find?_eq_none.mp hnone (x,y) (by
    apply List.mem_flatMap.mpr
    refine ⟨x,all x,?_⟩
    exact List.mem_map.mpr ⟨y,all y,rfl⟩)
  have hx' : (state x).isSome=true := by simpa [seen] using hx
  have hy' : state y=none := by simpa [seen] using hy
  simp [eligible,hx',hy'] at hh
  omega

/-- After n scans from any nonempty state, the search is closed. Its only loop
bound is the number of vertices, rather than a number of possible paths. -/
theorem search_closed (vertices : List α) (c : Capacity α) (f : Assignment α)
    (fuel : Nat) (state : SearchState α)
    (enough : Fintype.card α < (seen state).card+fuel) :
    nextEdge vertices c f (residualSearch vertices c f fuel state)=none := by
  induction fuel generalizing state with
  | zero =>
    have bound : (seen state).card≤Fintype.card α := Finset.card_le_univ _
    omega
  | succ fuel ih =>
    cases hn : nextEdge vertices c f state with
    | none => simpa [residualSearch,hn] using hn
    | some e =>
      obtain ⟨x,y⟩ := e
      have growth := advance_card vertices c f state x y hn
      simpa [residualSearch,hn] using ih (advance state x y) (by omega)

theorem search_good (vertices : List α) (c : Capacity α) (f : Assignment α)
    (s : α) (fuel : Nat) (state : SearchState α) (good : GoodSearch c f s state) :
    GoodSearch c f s (residualSearch vertices c f fuel state) := by
  induction fuel generalizing state with
  | zero => exact good
  | succ fuel ih =>
    cases hn : nextEdge vertices c f state with
    | none => simpa [residualSearch,hn] using good
    | some e =>
      obtain ⟨x,y⟩ := e
      simpa [residualSearch,hn] using ih (advance state x y) (advance_good vertices c f s state x y good hn)

end QuartetApprox.MinCut.Flow
