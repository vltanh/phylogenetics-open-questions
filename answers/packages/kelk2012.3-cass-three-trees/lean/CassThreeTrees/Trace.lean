module

public import CassThreeTrees.Cases

@[expose] public section
namespace CassThreeTrees

section

open Finset

def removeTwo : Deletion := ⟨2,⟨[12,16,32,64,128],[12,240,144,96,28,224,112,48],false⟩⟩
def removeEight : Deletion := ⟨128,⟨[64,32,16,12],[12,112,16,96,28,48],false⟩⟩
def removeFive : Deletion := ⟨16,⟨[64,32,12],[12,96,32],false⟩⟩

def baseProfile := seed removeFive.later
def baseGraph := seedDiagram removeFive.later
def atFive := expansion removeEight.later removeFive baseProfile
def withFive := attach atFive 16 1 2
def graphFive := hang (expandDiagram removeEight.later removeFive baseGraph) 16 1 2
def atEight := expansion removeTwo.later removeEight withFive
def withEight := attach atEight 128 0 8
def graphEight := hang (expandDiagram removeTwo.later removeEight graphFive) 128 0 8
def atTwo := expansion firstOne.later removeTwo withEight
def withTwo := attach atTwo 2 0 2
def graphTwo := hang (expandDiagram firstOne.later removeTwo graphEight) 2 0 2
def atOne := expansion initial firstOne withTwo
def withOne := attach atOne 1 17 20
def graphOne := hang (expandDiagram initial firstOne graphTwo) 1 17 20

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem trace_base (p : Policy) : RawCass p 0 removeFive.later baseProfile baseGraph :=
  .tree (by decide +kernel)

theorem trace_five (p : Policy) : RawCass p 1 removeEight.later withFive graphFive := by
  apply RawCass.grow removeFive 1 2 _ (trace_base p)
  · apply allowed_iff.mpr
    decide +kernel
  · rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem trace_eight (p : Policy) : RawCass p 2 removeTwo.later withEight graphEight := by
  apply RawCass.grow removeEight 0 8 _ (trace_five p)
  · apply allowed_iff.mpr
    decide +kernel
  · rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem trace_two (p : Policy) : RawCass p 3 firstOne.later withTwo graphTwo := by
  apply RawCass.grow removeTwo 0 2 _ (trace_eight p)
  · apply allowed_iff.mpr
    decide +kernel
  · rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem trace_one (p : Policy) : RawCass p 4 initial withOne graphOne := by
  apply RawCass.grow firstOne 17 20 _ (trace_two p)
  · apply allowed_iff.mpr
    decide +kernel
  · rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

theorem cass_can_return_level_four (p : Policy) :
    (∃ q, RawCass p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧
    qualifying (clean finalDiagram finalOrder) 4 := by
  have h : graphOne = finalDiagram := by decide +kernel
  refine ⟨⟨_, h ▸ trace_one p⟩, ?_⟩
  unfold qualifying
  decide +kernel

end

end CassThreeTrees
