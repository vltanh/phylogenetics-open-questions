module
public import QuartetApprox.MinCutWordCapacityCell
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityLoops
open WordProgram
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def rowSlots : Fin 3 → Fin 27 := ![17,21,23]
def outerSlots : Fin 3 → Fin 27 := ![17,22,23]
theorem rowSlots_injective : Function.Injective rowSlots := by decide
theorem outerSlots_injective : Function.Injective outerSlots := by decide
def rowProgram := rangeProgram CapacityCell.program rowSlots (20 : Fin 27)
def program := rangeProgram rowProgram outerSlots (19 : Fin 27)
def rowWrites : Finset (Fin 27) := insert 20 (insert 21 CapacityCell.writes)
def writes := streamMutable rowWrites outerSlots (19 : Fin 27)

theorem code_update {n : Nat} (W : Nat) (entry : Capacity.WordMatrix n) (r : RegisterFile 26)
    (i : Fin 27) (word : List Bool) (outside : i≠18) (code : CapacityCell.Code W entry r) :
    CapacityCell.Code W entry (Function.update r i word) := by
  exact ⟨(Function.update_of_ne outside.symm _ _).trans code.1,code.2⟩

theorem row_runs (vs : List Nat) (qs : List (Request Nat)) (W S : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) (storage : storageBound vs.length W≤S)
    (x : Fin vs.length) (entry : Capacity.WordMatrix vs.length) (r : RegisterFile 26)
    (small : WordBound S r) (vertices : r 16=Capacity.verticesWord vs) (requests : r 2=Capacity.requestsWord qs)
    (count : r 17=List.replicate vs.length true) (row : r 19=List.replicate x.val true)
    (code : CapacityCell.Code W entry r) (temp : r 23=[]) :
    rowProgram.Runs (600*(S+1)^3) r (fun final => StreamFrame rowWrites final r ∧ WordBound S final ∧
      CapacityCell.Code W (Capacity.rowFilled (CapacityCell.target vs qs) x entry) final) := by
  have nS : vs.length≤S := (storageBound_basics vs.length W).1.trans storage
  have run := rangeFold_runs CapacityCell.program rowSlots rowSlots_injective (20 : Fin 27)
    (by decide) (by decide) (by decide) CapacityCell.writes (by decide) (by decide) (by decide) (by decide)
    vs.length S (500*(S+1)^2) nS (Capacity.rowNext (CapacityCell.target vs qs) x) entry
    (CapacityCell.Code W)
    (by
      intro state current i word hi hcode
      apply code_update W state current i word _ hcode
      rcases hi with rfl|rfl|rfl <;> decide)
    r count small code (by
      intro current hc state currentFile frame bound currentCode count' index' temp'
      have v : currentFile 16=Capacity.verticesWord vs := (frame 16 (by decide)).trans vertices
      have q : currentFile 2=Capacity.requestsWord qs := (frame 2 (by decide)).trans requests
      have xr : currentFile 19=List.replicate x.val true := (frame 19 (by decide)).trans row
      have body := CapacityCell.program_runs vs qs W S weight storage x ⟨current,hc⟩ state currentFile
        bound v q xr index' currentCode
      apply body.post
      intro final hpost
      exact ⟨hpost.1,hpost.2.1,by simpa only [Capacity.rowNext,dif_pos hc] using hpost.2.2⟩)
  obtain ⟨final,he,hpost⟩ := run
  have hr : rowProgram.Runs (S*(500*(S+1)^2+15)+16) r (fun final =>
      StreamFrame rowWrites final r ∧ WordBound S final ∧
        CapacityCell.Code W (Capacity.rowFilled (CapacityCell.target vs qs) x entry) final) := by
    refine ⟨final,he,?_,hpost.2.1,?_⟩
    · intro j hj
      by_cases ht : j=23
      · subst j
        exact hpost.2.2.2.2.2.trans temp.symm
      · have hout : j∉streamMutable CapacityCell.writes rowSlots (20 : Fin 27) := by
          have hh : j≠20 ∧ j≠21 ∧ j∉CapacityCell.writes := by
            simpa only [rowWrites,Finset.mem_insert,not_or] using hj
          simpa only [streamMutable,rowSlots,Matrix.cons_val,Finset.mem_insert,not_or] using
            And.intro hh.1 (And.intro hh.2.1 (And.intro ht hh.2.2))
        exact hpost.1 j hout
    · simpa only [Capacity.rowFilled] using hpost.2.2.1
  exact hr.mono (by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

/-- Two actual unary position loops fill every matrix cell. Each cell
executes source-label lookups, complete request scanning, and array writes. -/
theorem program_runs (vs : List Nat) (qs : List (Request Nat)) (W S : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) (storage : storageBound vs.length W≤S)
    (entry : Capacity.WordMatrix vs.length) (r : RegisterFile 26) (small : WordBound S r)
    (vertices : r 16=Capacity.verticesWord vs) (requests : r 2=Capacity.requestsWord qs)
    (count : r 17=List.replicate vs.length true) (code : CapacityCell.Code W entry r) :
    program.Runs (700*(S+1)^4) r (fun final => StreamFrame writes final r ∧ WordBound S final ∧
      CapacityCell.Code W (CapacityCell.target vs qs) final) := by
  have nS : vs.length≤S := (storageBound_basics vs.length W).1.trans storage
  have run := rangeFold_runs rowProgram outerSlots outerSlots_injective (19 : Fin 27)
    (by decide) (by decide) (by decide) rowWrites (by decide) (by decide) (by decide) (by decide)
    vs.length S (600*(S+1)^3) nS (Capacity.matrixNext (CapacityCell.target vs qs)) entry
    (CapacityCell.Code W)
    (by
      intro state current i word hi hcode
      apply code_update W state current i word _ hcode
      rcases hi with rfl|rfl|rfl <;> decide)
    r count small code (by
      intro current hc state currentFile frame bound currentCode count' index' temp'
      have v : currentFile 16=Capacity.verticesWord vs := (frame 16 (by decide)).trans vertices
      have q : currentFile 2=Capacity.requestsWord qs := (frame 2 (by decide)).trans requests
      have row := row_runs vs qs W S weight storage ⟨current,hc⟩ state currentFile bound v q count' index' currentCode temp'
      apply row.post
      intro final hpost
      exact ⟨hpost.1,hpost.2.1,by simpa only [Capacity.matrixNext,dif_pos hc] using hpost.2.2⟩)
  obtain ⟨final,he,hpost⟩ := run
  have hr : program.Runs (S*(600*(S+1)^3+15)+16) r (fun final =>
      StreamFrame writes final r ∧ WordBound S final ∧ CapacityCell.Code W (CapacityCell.target vs qs) final) := by
    refine ⟨final,he,hpost.1,hpost.2.1,?_⟩
    simpa only [Capacity.matrix_filled] using hpost.2.2.1
  exact hr.mono (by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control CapacityCell.program) := CapacityCell.program_finite
  letI : Fintype (Control CapacityCell.program) := Fintype.ofFinite _
  infer_instance

end QuartetApprox.MinCut.Word.CapacityLoops
