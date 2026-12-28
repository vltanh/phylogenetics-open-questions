module
public import QuartetApprox.MinCutWordPartitionVertexFrame
public import QuartetApprox.MinCutWordPartitionFilter
public import QuartetApprox.MinCutWordPartitionPrepend
public import QuartetApprox.MinCutWordPartitionMetadata
@[expose] public section
namespace QuartetApprox.MinCut.Word.Partition
open WordProgram

def verticesSlot (side : Bool) : Fin 39 := if side then 3 else 4
def requestsSlot (side : Bool) : Fin 39 := if side then 5 else 6
def childSlot (side : Bool) : Fin 39 := if side then 7 else 8

def vertexSlots : Fin 11 → Fin 39 := ![0,2,3,4,9,10,11,12,13,14,15]
def filterCopy : Fin 3 → Fin 39 := ![1,16,35]
def filterSlots (side : Bool) : Fin 21 → Fin 39 :=
  ![verticesSlot side,16,requestsSlot side,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
def packRequestSlots (side : Bool) : Fin 5 → Fin 39 := ![requestsSlot side,childSlot side,36,37,38]
def packVertexSlots (side : Bool) : Fin 5 → Fin 39 := ![verticesSlot side,childSlot side,36,37,38]
theorem vertexSlots_injective : Function.Injective vertexSlots := by decide
theorem filterCopy_injective : Function.Injective filterCopy := by decide
theorem filterSlots_injective (side : Bool) : Function.Injective (filterSlots side) := by cases side <;> decide
theorem packRequestSlots_injective (side : Bool) : Function.Injective (packRequestSlots side) := by cases side <;> decide
theorem packVertexSlots_injective (side : Bool) : Function.Injective (packVertexSlots side) := by cases side <;> decide

def vertexStage := PartitionVertex.program.mapRegisters vertexSlots
def filterStage (side : Bool) := sequence (copyProgram filterCopy) (PartitionFilter.program.mapRegisters (filterSlots side))
def packStage (side : Bool) := sequence (clearProgram (childSlot side))
  (sequence (PartitionPrepend.program.mapRegisters (packRequestSlots side))
    (PartitionPrepend.program.mapRegisters (packVertexSlots side)))
def requestsStage := sequence (filterStage true) (filterStage false)
def packPair := sequence (packStage true) (packStage false)
def program := sequence vertexStage (sequence requestsStage packPair)

structure VerticesReady (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) : Prop where
  vertices : r 0=Capacity.verticesWord vs
  requests : r 1=Capacity.requestsWord qs
  pathCode : r 2=encodeWords paths
  left : r 3=Capacity.verticesWord (selectVertices true vs paths)
  right : r 4=Capacity.verticesWord (selectVertices false vs paths)
  small : WordBound S r

structure RequestsReady (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) extends VerticesReady vs paths qs S r : Prop where
  leftRequests : r 5=Capacity.requestsWord (filterRequests (selectVertices true vs paths) qs)
  rightRequests : r 6=Capacity.requestsWord (filterRequests (selectVertices false vs paths) qs)

end QuartetApprox.MinCut.Word.Partition
