module
public import QuartetApprox.TreeWordClassesLoopOutput
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram

def leafCoefficient (b : Nat) (t : Tree Nat) (count : Nat) :=
  (41*b+15)+(2000*((edgeNames t).length+1)*((TreeWordTemplate.pairIndices b).length+1)+41*count+5)+15

theorem leafClock_polynomial (b : Nat) (t : Tree Nat) (count S : Nat) :
    leafClock b t count S≤leafCoefficient b t count*(S+1)^4 := by
  have hb : 1≤S+1 := by omega
  have hpow : S+1≤(S+1)^4 := by simpa only [pow_one] using pow_le_pow_right' hb (show 1≤4 by decide)
  have hone : 1≤(S+1)^4 := Nat.one_le_pow 4 (S+1) (by omega)
  have ha := Nat.mul_le_mul_left (41*b+15) hpow
  have h15 := Nat.mul_le_mul_left 15 hone
  unfold leafClock anchorClock extraClock leafCoefficient
  nlinarith

theorem loopClock_polynomial (b : Nat) (t : Tree Nat) (count n S : Nat) (hn : n≤S) :
    loopClock b t count n S≤(leafCoefficient b t count+100)*(S+1)^5 := by
  let X := S+1
  let P := X^4
  let Q := X^5
  let C := leafCoefficient b t count
  have hx : 1≤X := by dsimp only [X]; omega
  have hq : X≤Q := by simpa only [pow_one] using pow_le_pow_right' hx (show 1≤5 by decide)
  have hl : leafClock b t count S≤C*P := leafClock_polynomial b t count S
  have hprod : n*leafClock b t count S≤C*Q := by
    calc
      _≤n*(C*P) := Nat.mul_le_mul_left n hl
      _≤X*(C*P) := Nat.mul_le_mul_right (C*P) (by dsimp only [X]; omega)
      _=C*Q := by dsimp only [Q,P]; rw [pow_succ]; ring
  have rest : 3*S+12*n+16+10*(S+1)≤100*Q := by
    calc
      _≤100*X := by dsimp only [X]; omega
      _≤100*Q := Nat.mul_le_mul_left 100 hq
  unfold loopClock rangeClock
  change 3*S+n*(leafClock b t count S+12)+16+10*(S+1)≤(C+100)*Q
  nlinarith

set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 60000 in
theorem leafProgram_finite {K b : Nat} (l : Layout K b) (t : Tree Nat) (e : Finset Nat)
    (sources : List (TreeWordCorrection.EditSource K)) : Finite (Control (leafProgram l t e sources)) := by
  letI : Fintype (Control (TreeWordCorrection.program l.correction sources)) := TreeWordCorrection.programFintype l.correction sources
  letI : Fintype (Control (TreeWordCorrection.program l.correction (TreeWordAnchorClass.sources l.anchor l.one l.two e))) :=
    TreeWordCorrection.programFintype l.correction (TreeWordAnchorClass.sources l.anchor l.one l.two e)
  dsimp only [leafProgram,leafFinish,anchorProgram,TreeWordAnchorClass.program,extraEmitProgram,extraProgram,predictProgram]
  infer_instance

set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 60000 in
theorem loopProgram_finite {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) (t : Tree Nat)
    (e : Finset Nat) (sources : List (TreeWordCorrection.EditSource K)) :
    Finite (Control (loopProgram l slot t e sources)) := by
  haveI : Finite (Control (leafProgram l t e sources)) := leafProgram_finite l t e sources
  letI : Fintype (Control (leafProgram l t e sources)) := Fintype.ofFinite _
  dsimp only [loopProgram,rangeProgram,WordProgram.rangeProgram]
  infer_instance

end QuartetApprox.TreeWordClasses
