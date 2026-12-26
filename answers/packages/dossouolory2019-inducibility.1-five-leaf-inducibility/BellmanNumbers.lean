module
public import BellmanData
import Mathlib.Tactic
@[expose] public section
namespace FiveLeaf.Bellman

def slopesOK (q : Data) (i : ℕ) : Bool :=
  let a := q.get i
  let b := q.get (i+1)
  let c := q.get (i+2)
  decide ((b.ordinate-a.ordinate)*(c.pos-b.pos) ≤ (c.ordinate-b.ordinate)*(b.pos-a.pos))

def nodesOK (q : Data) (n : ℕ) (i : ℕ) : Bool :=
  let p := q.get i
  decide (q.v*p.pos*(6*q.d+p.pos)^4 ≤ 16*p.ordinate*q.d^5) &&
    (decide (n ≤ i) || decide (p.pos<(q.get (i+1)).pos)) &&
    (decide (n ≤ i+1) || slopesOK q i)

def slab (b : ℕ) :=
  (checkBox proofData 1069 25 (32*b+1) (min (32*b+32) 1069) 0 1069 (hints b)).1

-- Each declaration checks at most 32 starting nodes and is processed serially.
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

theorem check_nodes : ((List.range 1070).all (nodesOK proofData 1069))=true := by decide +kernel

theorem slab0 : slab 0=true := by decide +kernel
theorem slab1 : slab 1=true := by decide +kernel
theorem slab2 : slab 2=true := by decide +kernel
theorem slab3 : slab 3=true := by decide +kernel
theorem slab4 : slab 4=true := by decide +kernel
theorem slab5 : slab 5=true := by decide +kernel
theorem slab6 : slab 6=true := by decide +kernel
theorem slab7 : slab 7=true := by decide +kernel
theorem slab8 : slab 8=true := by decide +kernel
theorem slab9 : slab 9=true := by decide +kernel
theorem slab10 : slab 10=true := by decide +kernel
theorem slab11 : slab 11=true := by decide +kernel
theorem slab12 : slab 12=true := by decide +kernel
theorem slab13 : slab 13=true := by decide +kernel
theorem slab14 : slab 14=true := by decide +kernel
theorem slab15 : slab 15=true := by decide +kernel
theorem slab16 : slab 16=true := by decide +kernel
theorem slab17 : slab 17=true := by decide +kernel
theorem slab18 : slab 18=true := by decide +kernel
theorem slab19 : slab 19=true := by decide +kernel
theorem slab20 : slab 20=true := by decide +kernel
theorem slab21 : slab 21=true := by decide +kernel
theorem slab22 : slab 22=true := by decide +kernel
theorem slab23 : slab 23=true := by decide +kernel
theorem slab24 : slab 24=true := by decide +kernel
theorem slab25 : slab 25=true := by decide +kernel
theorem slab26 : slab 26=true := by decide +kernel
theorem slab27 : slab 27=true := by decide +kernel
theorem slab28 : slab 28=true := by decide +kernel
theorem slab29 : slab 29=true := by decide +kernel
theorem slab30 : slab 30=true := by decide +kernel
theorem slab31 : slab 31=true := by decide +kernel
theorem slab32 : slab 32=true := by decide +kernel
theorem slab33 : slab 33=true := by decide +kernel

theorem checked_slabs (b : ℕ) (h : b<34) : slab b=true := by
  interval_cases b
  · exact slab0
  · exact slab1
  · exact slab2
  · exact slab3
  · exact slab4
  · exact slab5
  · exact slab6
  · exact slab7
  · exact slab8
  · exact slab9
  · exact slab10
  · exact slab11
  · exact slab12
  · exact slab13
  · exact slab14
  · exact slab15
  · exact slab16
  · exact slab17
  · exact slab18
  · exact slab19
  · exact slab20
  · exact slab21
  · exact slab22
  · exact slab23
  · exact slab24
  · exact slab25
  · exact slab26
  · exact slab27
  · exact slab28
  · exact slab29
  · exact slab30
  · exact slab31
  · exact slab32
  · exact slab33

end FiveLeaf.Bellman
