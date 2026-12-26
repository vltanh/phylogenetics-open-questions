module
public import QuartetApprox.MinCutWordCandidate
public import QuartetApprox.MachineWordBits
public import QuartetApprox.MachineWordRuns
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def pairFetchSlots : Fin 14 → Fin 17 := Fin.castLE (by decide)

theorem pairFetchSlots_injective : Function.Injective pairFetchSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 17 => k.val) h)

def pairFetchProgram := fetchProgram.mapRegisters pairFetchSlots

noncomputable def pairFetched {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) : RegisterFile 16 :=
  Function.extend pairFetchSlots
    (candidateRegisters c f W state x y (fun i => r (pairFetchSlots i))) r

theorem eval_pairFetch {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) (S : Nat) (size : ∀ i,(r i).length≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hx : r 3=nodeWord x) (hy : r 4=nodeWord y)
    (hW : r 5=List.replicate W true) :
    pairFetchProgram.eval (270*(S+1)) ⟨pairFetchProgram.start,r⟩=
      some ⟨candidateTerminal c f W state x y,pairFetched c f W state x y r⟩ := by
  let small : RegisterFile 13 := fun i => r (pairFetchSlots i)
  have he := eval_candidate c f W state x y small S (fun i => size _)
    hcap hflow hstate hx hy hW
  have hm := eval_mapRegisters fetchProgram pairFetchSlots pairFetchSlots_injective r
    (270*(S+1)) ⟨fetchProgram.start,small⟩
  rw [he,Option.map_some] at hm
  have hi : Function.extend pairFetchSlots small r=r := by
    funext j
    by_cases hj : ∃ i,pairFetchSlots i=j
    · obtain ⟨i,rfl⟩ := hj
      exact pairFetchSlots_injective.extend_apply small r i
    · exact Function.extend_apply' _ _ _ hj
  simpa only [pairFetchProgram,pairFetched,WordConfig.mapRegisters,hi,small,
    WordProgram.mapRegisters] using hm

theorem pairFetched_low {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) (j : Fin 6) :
    pairFetched c f W state x y r (Fin.castLE (by decide : 6≤17) j)=
      r (Fin.castLE (by decide : 6≤17) j) := by
  have h := candidateRegisters_sources c f W state x y
    (fun i => r (pairFetchSlots i)) j
  have hi := pairFetchSlots_injective.extend_apply
    (candidateRegisters c f W state x y (fun i => r (pairFetchSlots i))) r (sourceSlot j)
  exact hi.trans h

theorem pairFetched_high {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) (j : Fin 17) (hj : 14≤j.val) :
    pairFetched c f W state x y r j=r j := by
  apply Function.extend_apply'
  rintro ⟨i,hi⟩
  have h := congrArg Fin.val hi
  have hh := i.isLt
  change i.val=j.val at h
  omega

theorem pairFetched_size {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 16)
    (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hW : r 5=List.replicate W true) :
    ∀ i,(pairFetched c f W state x y r i).length≤S := by
  have small := candidateRegisters_size c f W capacityBound skew bound state x y
    (fun i => r (pairFetchSlots i)) S (fun i => size _) big hcap hflow hstate hW
  intro j
  by_cases hj : j.val<14
  · let i : Fin 14 := ⟨j.val,hj⟩
    have hi : pairFetchSlots i=j := Fin.ext rfl
    rw [← hi]
    simpa only [pairFetched,pairFetchSlots_injective.extend_apply] using small i
  · rw [pairFetched_high c f W state x y r j (by omega)]
    exact size j

def rememberXSlots : Fin 3 → Fin 17 := ![3,15,13]
def rememberYSlots : Fin 3 → Fin 17 := ![4,16,13]
theorem rememberXSlots_injective : Function.Injective rememberXSlots := by decide
theorem rememberYSlots_injective : Function.Injective rememberYSlots := by decide

def rememberProgram := sequence (copyProgram rememberXSlots)
  (sequence (copyProgram rememberYSlots) (WordPush.program (14 : Fin 17) true))

def remembered (r : RegisterFile 16) : RegisterFile 16 :=
  let copied := copyRegisters rememberYSlots (copyRegisters rememberXSlots r)
  Function.update copied 14 (true::copied 14)

theorem remembered_values (r : RegisterFile 16) :
    remembered r 14=true::r 14 ∧ remembered r 15=r 3 ∧ remembered r 16=r 4 := by
  simp [remembered,copyRegisters,rememberXSlots,rememberYSlots]

theorem remembered_frame (r : RegisterFile 16) (j : Fin 17)
    (h13 : j≠13) (h14 : j≠14) (h15 : j≠15) (h16 : j≠16) :
    remembered r j=r j := by
  simp [remembered,copyRegisters,rememberYSlots,rememberXSlots,h13,h14,h15,h16]

theorem remembered_size (r : RegisterFile 16) (S : Nat) (size : ∀ i,(r i).length≤S)
    (positive : 1≤S) (empty : r 14=[]) : ∀ i,(remembered r i).length≤S := by
  intro i
  by_cases h14 : i=14
  · subst i
    simp only [(remembered_values r).1,empty,List.length_cons,List.length_nil]
    exact positive
  · by_cases h15 : i=15
    · subst i
      rw [(remembered_values r).2.1]
      exact size 3
    · by_cases h16 : i=16
      · subst i
        rw [(remembered_values r).2.2]
        exact size 4
      · by_cases h13 : i=13
        · subst i
          simp [remembered,copyRegisters,rememberYSlots,rememberXSlots]
        · rw [remembered_frame r i h13 h14 h15 h16]
          exact size i

/-- Copy the actual two loop indices into the saved witness registers, then
set the found flag. These are literal copy/push instructions with a linear clock. -/
theorem eval_remember (r : RegisterFile 16) (S : Nat) (size : ∀ i,(r i).length≤S) :
    rememberProgram.eval (24*(S+1)) ⟨rememberProgram.start,r⟩=
      some ⟨.second (.second true),remembered r⟩ := by
  let rX := copyRegisters rememberXSlots r
  let rY := copyRegisters rememberYSlots rX
  let tX := (r 15).length+(r 13).length+7*(r 3).length+10
  let tY := (r 16).length+7*(r 4).length+10
  have hx := copyProgram_eval rememberXSlots rememberXSlots_injective r
  have hy := copyProgram_eval rememberYSlots rememberYSlots_injective rX
  have hy' : (copyProgram rememberYSlots).eval tY ⟨(copyProgram rememberYSlots).start,rX⟩=
      some ⟨.second (.second .halt),rY⟩ := by
    simpa [tY,rX,rY,copyRegisters,rememberXSlots,rememberYSlots] using hy
  have hp := WordPush.eval_push (14 : Fin 17) true rY
  have htail := sequence_eval (copyProgram rememberYSlots) (WordPush.program (14 : Fin 17) true)
    tY _ _ 2 _ hy' hp
  have hall := sequence_eval (copyProgram rememberXSlots)
    (sequence (copyProgram rememberYSlots) (WordPush.program (14 : Fin 17) true))
    tX _ _ (tY+2+1) _ hx htail
  have hclock : tX+(tY+2+1)+1≤24*(S+1) := by
    have h3 := size 3
    have h4 := size 4
    have h13 := size 13
    have h15 := size 15
    have h16 := size 16
    dsimp [tX,tY]
    omega
  have hpad := rememberProgram.eval_add_fuel (tX+(tY+2+1)+1)
    (24*(S+1)-(tX+(tY+2+1)+1)) _ _ hall
  simpa only [Nat.add_sub_of_le hclock,rememberProgram,remembered,rX,rY,
    WordConfig.mapState,WordProgram.sequence] using hpad

end QuartetApprox.MinCut.Word
