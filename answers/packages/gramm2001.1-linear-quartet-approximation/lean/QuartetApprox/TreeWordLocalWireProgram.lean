module
public import QuartetApprox.TreeWordLocalWirePieces
@[expose] public section
namespace QuartetApprox.TreeWordLocalWire
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def finish := sequence restoreRequests pack
def afterSave := sequence TreeWordRouteLoops.program finish
def afterVertices := sequence saveVertices afterSave
def program := sequence TreeWordVertexInput.program afterVertices
def clock (S : Nat) := 1300*(S+1)^4

/-- Concrete local-input frontend: the literal source profile and computed
class array produce the exact two-word local solver input. All source
projection, ordering, marker labels and unit weights have been proved. -/
theorem wire_runs (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n S : Nat) (sub : extra⊆Finset.range n)
    (nS : n ≤ S) (data : Profile) (r : RegisterFile 31) (input : r 18=inputCode 3 n data)
    (array : r 15=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S)
    (wireSize : (TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e).length ≤ S) :
    program.Runs (clock S) r (fun final =>
      final 0=TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e ∧
      (∀ i,(final i).length ≤ S) ∧ final 15=r 15) := by
  let vs := encodeWords ((TreeWordLocalInput.vertices extra loc e).map unary)
  let qs := encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map TreeWordLocalInput.requestWord)
  have hparts : vs.length ≤ S ∧ qs.length ≤ S := by
    have h := wireSize
    simp only [TreeWordLocalInput.inputWord,encodeWords_cons,encodeWords_nil,List.length_append,
      encodeWord_length,List.length_nil] at h
    dsimp only [vs,qs]
    constructor <;> omega
  obtain ⟨v,hv,vpost⟩ := TreeWordVertexInput.vertices_runs B extra loc e he n S sub nS data r input array small oldAcc
  let r1 := savedRegisters vs v.registers
  have hsave := eval_save vs v.registers vpost.2.2.2.1
  have small1 : StreamSmall S (18 : Fin 32) 20 r1 := saved_small vs v.registers S vpost.2.1 hparts.1
  have array1 : r1 15=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)) := by
    have h := (vpost.1 15 (by decide)).trans array
    simpa [r1,savedRegisters,Function.update] using h
  have n1 : r1 19=unary n := by simpa [r1,savedRegisters,Function.update] using vpost.2.2.2.2
  have source1 : r1 18=tagStream ((choose 3 (List.range n)).map data) := by
    simpa [r1,savedRegisters,Function.update] using vpost.2.2.1
  have vertex1 : r1 16=vs := by simp [r1,savedRegisters]
  have empty1 : r1 20=[] := by simp [r1,savedRegisters,Function.update]
  obtain ⟨q,hq,qpost⟩ := TreeWordRouteLoops.requests_runs B extra loc e he n S nS data r1 array1 small1 n1 source1
  have sourceQ : q.registers 20=qs.reverse := by simpa only [empty1,List.append_nil] using qpost.2.2.2
  have vertexQ : q.registers 16=vs := (qpost.1 16 (by decide)).trans vertex1
  have arrayQ : q.registers 15=r 15 :=
    (qpost.1 15 (by decide)).trans (by simpa [r1,savedRegisters,Function.update] using vpost.1 15 (by decide))
  let r2 := restoredRegisters qs q.registers
  have hrestore := eval_restore qs q.registers sourceQ qpost.2.2.1
  have small2 : StreamSmall S (18 : Fin 32) 20 r2 := restored_small qs q.registers S qpost.2.1
  have vertex2 : r2 16=vs := by simpa [r2,restoredRegisters,Function.update] using vertexQ
  have request2 : r2 18=qs := by simp [r2,restoredRegisters]
  have empty2 : r2 20=[] := by simp [r2,restoredRegisters,Function.update]
  have bound2 : ∀ i,(r2 i).length ≤ S := by
    intro i
    by_cases h18 : i=18
    · simpa only [h18,request2] using hparts.2
    by_cases h20 : i=20
    · simp only [h20,empty2,List.length_nil]; omega
    exact small2 i h18 h20
  have packedSize : (encodeWords [r2 16,r2 18]).length ≤ S := by
    rw [vertex2,request2]
    exact wireSize
  let post := fun final : RegisterFile 31 =>
    final 0=TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e ∧
      (∀ i,(final i).length ≤ S) ∧ final 15=r 15
  have hpack : pack.Runs (packClock r2) r2 post := by
    refine ⟨⟨.second (.second (.second (.second .halt))),packedRegisters r2⟩,eval_pack r2,?_,
      packed_bound r2 S bound2 packedSize,?_⟩
    · simp only [packedRegisters,Function.update_self,vertex2,request2]
      rfl
    · simpa [packedRegisters,r2,restoredRegisters,Function.update] using arrayQ
  have hfinish : finish.Runs ((2*qs.length+2)+packClock r2+1) q.registers post :=
    runs_sequence restoreRequests pack _ _ _ post ⟨⟨.halt,r2⟩,hrestore,hpack⟩
  have hafterSave : afterSave.Runs (TreeWordRouteLoops.allClock S+((2*qs.length+2)+packClock r2+1)+1) r1 post :=
    runs_sequence TreeWordRouteLoops.program finish _ _ _ post ⟨q,hq,hfinish⟩
  have hafterVertices : afterVertices.Runs
      ((v.registers 16).length+2*vs.length+5+
        (TreeWordRouteLoops.allClock S+((2*qs.length+2)+packClock r2+1)+1)+1) v.registers post :=
    runs_sequence saveVertices afterSave _ _ _ post ⟨⟨.second .halt,r1⟩,hsave,hafterSave⟩
  have hwhole := runs_sequence TreeWordVertexInput.program afterVertices _ _ r post ⟨v,hv,hafterVertices⟩
  exact hwhole.mono (by
    have h16 := vpost.2.1 16 (by decide) (by decide)
    have hloop := TreeWordRouteLoops.allClock_polynomial S
    have hpackClock := packClock_bound r2 S bound2
    dsimp only [clock,TreeWordVertexInput.clock]
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordLocalWire
