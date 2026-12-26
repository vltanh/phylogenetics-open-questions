import TriplePrediction.Stretch

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TriplePrediction

/-! These integer tables are proof certificates, not measured numerical values.
Every entry and every local inequality is checked by Lean's ordinary `decide`.
No external solver output is trusted. -/

def goodTable : List ℤ :=
  [
   0,2,4,6,8,2,3,4,6,8,4,4,6,6,8,6,6,7,8,8,8,8,8,10,10,
   2,3,4,6,8,2,2,2,4,6,4,3,4,4,6,6,5,5,6,6,8,7,6,8,8,
   4,5,5,7,9,4,4,3,5,7,5,4,4,4,6,7,6,5,6,6,8,7,5,7,8,
   6,7,7,8,10,6,6,5,6,8,7,6,6,5,7,8,7,6,6,6,9,8,6,7,8,
   8,8,9,9,10,8,7,7,7,8,8,6,7,5,6,9,7,7,6,5,11,9,8,8,7]

def goodPotential (p : Point) : ℤ :=
  goodTable.getD (25*p.x+5*p.y+p.z) 0

theorem good_certified : Certified 4 .triple goodWords goodPotential := by
  unfold Certified
  decide

def goodWitness : List Mask :=
  [⟨true,false,true⟩, ⟨true,true,true⟩, ⟨true,true,true⟩, ⟨true,true,true⟩, ⟨false,true,false⟩]

theorem good_witness_checked :
    safe 4 zero goodWitness = true ∧
    finish zero goodWitness = ⟨4,4,4⟩ ∧
    score .triple goodWords zero goodWitness = 7 := by
  decide

theorem good_endpoints : goodPotential zero = 0 ∧ goodPotential ⟨4,4,4⟩ = 7 := by
  decide

def badTable : List ℤ :=
  [
   0,2,4,6,8,2,2,4,6,8,4,4,4,6,7,6,6,6,7,8,8,8,8,8,10,
   2,3,5,6,8,2,2,4,4,6,4,4,4,5,6,6,6,6,6,7,8,8,8,6,8,
   4,5,6,7,9,4,4,5,5,7,5,4,4,5,6,7,6,6,6,7,8,7,8,6,8,
   6,7,8,8,10,6,6,7,6,8,7,6,6,6,7,8,7,6,6,7,9,8,7,6,8,
   8,8,9,10,10,8,7,8,8,8,8,6,6,8,6,9,7,6,7,6,11,9,8,8,8]

def badPotential (p : Point) : ℤ :=
  badTable.getD (25*p.x+5*p.y+p.z) 0

theorem bad_certified : Certified 4 .triple badWords badPotential := by
  unfold Certified
  decide

def badWitness : List Mask :=
  [⟨true,true,true⟩, ⟨true,true,true⟩, ⟨true,true,true⟩, ⟨true,true,true⟩]

theorem bad_witness_checked :
    safe 4 zero badWitness = true ∧
    finish zero badWitness = ⟨4,4,4⟩ ∧
    score .triple badWords zero badWitness = 8 := by
  decide

theorem bad_endpoints : badPotential zero = 0 ∧ badPotential ⟨4,4,4⟩ = 8 := by
  decide

def xyTable : List ℤ :=
  [
   0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,
   1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,
   2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,
   3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   4,4,4,4,4,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3]

def xyPotential (p : Point) : ℤ :=
  xyTable.getD (25*p.x+5*p.y+p.z) 0

theorem xy_certified : Certified 4 .pair xyWords xyPotential := by
  unfold Certified
  decide

def xyWitness : List Mask :=
  [⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩]

theorem xy_witness_checked :
    safe 4 zero xyWitness = true ∧
    finish zero xyWitness = ⟨4,4,0⟩ ∧
    score .pair xyWords zero xyWitness = 3 := by
  decide

theorem xy_endpoints : xyPotential zero = 0 ∧ xyPotential ⟨4,4,0⟩ = 3 := by
  decide

def xgTable : List ℤ :=
  [
   0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,
   1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,
   2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,
   3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,
   4,4,4,4,4,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2]

def xgPotential (p : Point) : ℤ :=
  xgTable.getD (25*p.x+5*p.y+p.z) 0

theorem xg_certified : Certified 4 .pair xgWords xgPotential := by
  unfold Certified
  decide

def xgWitness : List Mask :=
  [⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩]

theorem xg_witness_checked :
    safe 4 zero xgWitness = true ∧
    finish zero xgWitness = ⟨4,4,0⟩ ∧
    score .pair xgWords zero xgWitness = 2 := by
  decide

theorem xg_endpoints : xgPotential zero = 0 ∧ xgPotential ⟨4,4,0⟩ = 2 := by
  decide

def xbTable : List ℤ :=
  [
   0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,
   1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,
   3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,3,3,3,3,3,
   4,4,4,4,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2]

def xbPotential (p : Point) : ℤ :=
  xbTable.getD (25*p.x+5*p.y+p.z) 0

theorem xb_certified : Certified 4 .pair xbWords xbPotential := by
  unfold Certified
  decide

def xbWitness : List Mask :=
  [⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩]

theorem xb_witness_checked :
    safe 4 zero xbWitness = true ∧
    finish zero xbWitness = ⟨4,4,0⟩ ∧
    score .pair xbWords zero xbWitness = 2 := by
  decide

theorem xb_endpoints : xbPotential zero = 0 ∧ xbPotential ⟨4,4,0⟩ = 2 := by
  decide

def ygTable : List ℤ :=
  [
   0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,
   1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,
   2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,
   3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,
   4,4,4,4,4,3,3,3,3,3,2,2,2,2,2,3,3,3,3,3,2,2,2,2,2]

def ygPotential (p : Point) : ℤ :=
  ygTable.getD (25*p.x+5*p.y+p.z) 0

theorem yg_certified : Certified 4 .pair ygWords ygPotential := by
  unfold Certified
  decide

def ygWitness : List Mask :=
  [⟨false,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,false,false⟩]

theorem yg_witness_checked :
    safe 4 zero ygWitness = true ∧
    finish zero ygWitness = ⟨4,4,0⟩ ∧
    score .pair ygWords zero ygWitness = 2 := by
  decide

theorem yg_endpoints : ygPotential zero = 0 ∧ ygPotential ⟨4,4,0⟩ = 2 := by
  decide

def ybTable : List ℤ :=
  [
   0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,4,4,4,4,4,
   1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,
   2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,
   3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,
   4,4,4,4,4,3,3,3,3,3,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2]

def ybPotential (p : Point) : ℤ :=
  ybTable.getD (25*p.x+5*p.y+p.z) 0

theorem yb_certified : Certified 4 .pair ybWords ybPotential := by
  unfold Certified
  decide

def ybWitness : List Mask :=
  [⟨true,false,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨true,true,false⟩, ⟨false,true,false⟩]

theorem yb_witness_checked :
    safe 4 zero ybWitness = true ∧
    finish zero ybWitness = ⟨4,4,0⟩ ∧
    score .pair ybWords zero ybWitness = 2 := by
  decide

theorem yb_endpoints : ybPotential zero = 0 ∧ ybPotential ⟨4,4,0⟩ = 2 := by
  decide

end TriplePrediction
