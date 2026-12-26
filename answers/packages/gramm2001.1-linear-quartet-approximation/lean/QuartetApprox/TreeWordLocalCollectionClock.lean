module
public import QuartetApprox.TreeWordLocalCollection
@[expose] public section
namespace QuartetApprox.TreeWordLocalCollection
open WordProgram TreeWordClasses
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def pipelineCoefficient (b : Nat) (t : Tree Nat) (count C : Nat) := leafCoefficient b t count+2000+200*C

theorem pipelineClock_polynomial (b : Nat) (t : Tree Nat) (count n C d S : Nat) (hn : n≤S) :
    pipelineClock b t count n C d S ≤ pipelineCoefficient b t count C*(S+1)^(d+6) := by
  have base : 1≤S+1 := by omega
  have hlinear : S+1≤(S+1)^(d+6) := by
    simpa only [pow_one] using pow_le_pow_right' base (show 1≤d+6 by omega)
  have hfour : (S+1)^4≤(S+1)^(d+6) := pow_le_pow_right' base (by omega)
  have hfiv : (S+1)^5≤(S+1)^(d+6) := pow_le_pow_right' base (by omega)
  have hcall : (S+1)^(d+1)≤(S+1)^(d+6) := pow_le_pow_right' base (by omega)
  have hone : 1≤(S+1)^(d+6) := Nat.one_le_pow _ _ (by omega)
  have hloop := (loopClock_polynomial b t count n S hn).trans
    (Nat.mul_le_mul_left (leafCoefficient b t count+100) hfiv)
  have h10 := Nat.mul_le_mul_left 10 hlinear
  have h20 := Nat.mul_le_mul_left 20 hlinear
  have h1300 := Nat.mul_le_mul_left 1300 hfour
  have hM := Nat.mul_le_mul_left (203+200*C) hcall
  unfold pipelineClock TreeWordLocalBackend.clock TreeWordLocalWire.clock TreeWordOriginalCall.clock pipelineCoefficient
  nlinarith

def coefficient (b : Nat) (t : Tree Nat) (count C : Nat) :=
  ((edgeNames t).length+1)*(pipelineCoefficient b t count C+2)

theorem clock_polynomial (b : Nat) (t : Tree Nat) (count n C d S : Nat) (hn : n≤S) :
    clock b t count n C d S ≤ coefficient b t count C*(S+1)^(d+6) := by
  have hp := pipelineClock_polynomial b t count n C d S hn
  have hone : 1≤(S+1)^(d+6) := Nat.one_le_pow _ _ (by omega)
  have hm := Nat.mul_le_mul_left (edgeNames t).length (Nat.add_le_add hp hone)
  unfold clock coefficient
  nlinarith

theorem program_finite {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (M : Machine) (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K)) (acc : Fin (K+1)) :
    Finite (Control (program l loop M t sources acc)) := by
  letI : ∀ i : Fin (edgeNames t).length,Fintype (Control (edgePrograms l loop M t sources acc i)) := fun i => by
    haveI : Finite (Control (edgePrograms l loop M t sources acc i)) :=
      pipelineProgram_finite l loop M t (TreeWordTemplate.edgeAt t i) sources acc
    exact Fintype.ofFinite _
  infer_instance

@[instance_reducible] noncomputable def programFintype {K b : Nat} (l : TreeWordClasses.Layout K b)
    (loop : Fin 3 → Fin (K+1)) (M : Machine) (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K))
    (acc : Fin (K+1)) : Fintype (Control (program l loop M t sources acc)) := by
  haveI : Finite (Control (program l loop M t sources acc)) := program_finite l loop M t sources acc
  exact Fintype.ofFinite _

end QuartetApprox.TreeWordLocalCollection
