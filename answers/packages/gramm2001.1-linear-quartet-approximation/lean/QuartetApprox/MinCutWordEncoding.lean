module
public import QuartetApprox.MinCutWordFetchRun
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def nodeWord {n : Nat} (i : Fin n) : List Bool := List.replicate i.val true

def pathWord {n : Nat} (p : List (Fin n)) : List Bool := encodeWords (p.map nodeWord)

def stateWord {n : Nat} (state : Flow.SearchState (Fin n)) (i : Fin n) : List Bool :=
  match state i with | none => [] | some p => pathWord p

def stateArray {n : Nat} (state : Flow.SearchState (Fin n)) : List Bool :=
  encodeWords ((List.finRange n).map (stateWord state))

def matrixArray {n : Nat} (entry : Fin n → Fin n → List Bool) : List Bool :=
  encodeWords ((List.finRange n).map (fun x => encodeWords ((List.finRange n).map (entry x))))

def capacityArray {n : Nat} (c : Flow.Capacity (Fin n)) : List Bool := matrixArray (fun x y => List.replicate (c x y) true)
def flowArray {n : Nat} (W : Nat) (f : Flow.Assignment (Fin n)) : List Bool :=
  matrixArray (fun x y => List.replicate (Flow.encodedFlow W f x y) true)

theorem encodeWords_empty_iff (words : List (List Bool)) : encodeWords words=[] ↔ words=[] := by
  constructor
  · intro h
    have bound := encodeWords_length_ge words
    rw [h,List.length_nil] at bound
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    rfl

theorem stateWord_empty_iff {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state) (x : Fin n) :
    stateWord state x=[] ↔ state x=none := by
  cases hx : state x with
  | none => simp [stateWord,hx]
  | some p =>
    have head := (Flow.residualPath_endpoint c f s x p (good.1 x p hx)).1
    have hp : p≠[] := by intro h; rw [h] at head; simp at head
    simp [stateWord,hx,pathWord,encodeWords_empty_iff,hp]

/-- The fetched finite control tests exactly the source search's eligible edge,
including the distinction between a missing path and the path to node zero. -/
theorem fetchFlag_matches_eligible {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (good : Flow.GoodSearch c f s state) (x y : Fin n) :
    fetchFlag (fetchTerminal (Flow.encodedFlow W f x y) (c x y) W (stateWord state x) (stateWord state y))=true ↔
      Flow.eligible c f state (x,y)=true := by
  rw [fetchFlag_terminal]
  have hx := stateWord_empty_iff c f s state good x
  have hy := stateWord_empty_iff c f s state good y
  have cmp := (Flow.flow_encoding c f W capacityBound skew bound x y).2.2
  constructor
  · rintro ⟨hcmp,hsource,htarget⟩
    have hn : state x≠none := by intro h; exact hsource (hx.mpr h)
    have hy' : state y=none := hy.mp htarget
    simp only [Flow.eligible,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none]
    refine ⟨⟨?_,hy'⟩,cmp.mp hcmp⟩
    cases hs : state x with
    | none => exact False.elim (hn hs)
    | some p => rfl
  · intro h
    have bits : ((state x).isSome=true ∧ state y=none) ∧ 0<Flow.residual c f x y := by
      simpa [Flow.eligible,Option.isNone_iff_eq_none] using h
    refine ⟨cmp.mpr bits.2,?_,hy.mpr bits.1.2⟩
    intro hnil
    have hn := hx.mp hnil
    simp [hn] at bits

theorem encodeWords_length_bound (words : List (List Bool)) (B : Nat)
    (bound : ∀ w∈words,w.length≤B) : (encodeWords words).length≤words.length*(2*B+1) := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    have hw := bound w (by simp)
    have ht := ih (fun v hv => bound v (List.mem_cons_of_mem w hv))
    simp only [encodeWords_cons,List.length_append,encodeWord_length,List.length_cons]
    nlinarith

theorem pathWord_length {n : Nat} (p : List (Fin n)) : (pathWord p).length≤p.length*(2*n+1) := by
  have hb := encodeWords_length_bound (p.map nodeWord) n (by
    intro word hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    simp only [nodeWord,List.length_replicate]
    exact i.isLt.le)
  simpa [pathWord] using hb

theorem stateWord_length {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state) (x : Fin n) :
    (stateWord state x).length≤n*(2*n+1) := by
  cases hx : state x with
  | none => simp [stateWord,hx]
  | some p =>
    have hp : p.length≤n := by simpa using Flow.residualPath_length c f s x p (good.1 x p hx)
    simpa only [stateWord,hx] using (pathWord_length p).trans (Nat.mul_le_mul_right _ hp)

theorem stateArray_length {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state) :
    (stateArray state).length≤n*(2*(n*(2*n+1))+1) := by
  have h := encodeWords_length_bound ((List.finRange n).map (stateWord state)) (n*(2*n+1)) (by
    intro word hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact stateWord_length c f s state good x)
  simpa [stateArray] using h

theorem matrixArray_length {n : Nat} (entry : Fin n → Fin n → List Bool) (B : Nat)
    (bound : ∀ x y,(entry x y).length≤B) :
    (matrixArray entry).length≤n*(2*(n*(2*B+1))+1) := by
  have row (x : Fin n) : (encodeWords ((List.finRange n).map (entry x))).length≤n*(2*B+1) := by
    have h := encodeWords_length_bound ((List.finRange n).map (entry x)) B (by
      intro word hw
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
      exact bound x y)
    simpa using h
  have h := encodeWords_length_bound ((List.finRange n).map (fun x => encodeWords ((List.finRange n).map (entry x))))
    (n*(2*B+1)) (by
      intro word hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact row x)
  simpa [matrixArray] using h

theorem capacityArray_length {n : Nat} (c : Flow.Capacity (Fin n)) (W : Nat)
    (bound : ∀ x y,c x y≤W) :
    (capacityArray c).length≤n*(2*(n*(2*W+1))+1) := by
  exact matrixArray_length (fun x y => List.replicate (c x y) true) W (by simpa using bound)

theorem flowArray_length {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) :
    (flowArray W f).length≤n*(2*(n*(4*W+1))+1) := by
  have h := matrixArray_length (fun x y => List.replicate (Flow.encodedFlow W f x y) true) (2*W) (by
    intro x y
    simp only [List.length_replicate]
    exact (Flow.flow_encoding c f W capacityBound skew bound x y).2.1)
  simpa only [flowArray,show 2*(2*W)+1=4*W+1 by omega] using h

/-- One polynomial storage budget covers matrices, path words, indices and the
sum W+c used by the actual finite residual-edge controller. -/
def storageBound (n W : Nat) : Nat :=
  1+n+2*W+n*(2*(n*(4*W+1))+1)+n*(2*(n*(2*n+1))+1)

theorem storageBound_basics (n W : Nat) : n≤ storageBound n W ∧ 2*W≤ storageBound n W ∧ 1≤ storageBound n W := by
  unfold storageBound
  omega

end QuartetApprox.MinCut.Word
