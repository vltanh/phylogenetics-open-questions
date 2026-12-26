module
public import QuartetApprox.TreeWordCandidateProgram
@[expose] public section
namespace QuartetApprox.TreeWordCandidate
open WordProgram TreeWordClasses
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def coefficient (b : Nat) (T : Tree Nat) (count CB CI : Nat) :=
  TreeWordLocalCollection.coefficient b T count CB+100*b+1000+200*CI

theorem clock_polynomial (b : Nat) (T : Tree Nat) (count n CB dB CI dI S : Nat) (hn : n≤S) :
    clock b T count n CB dB CI dI S ≤ coefficient b T count CB CI*(S+1)^(dB+dI+8) := by
  let P := (S+1)^(dB+dI+8)
  have hbase : 1≤S+1 := by omega
  have hlin : S+1≤P := by
    simpa only [pow_one,P] using pow_le_pow_right' hbase (show 1≤dB+dI+8 by omega)
  have hone : 1≤P := Nat.one_le_pow _ _ (by omega)
  have hcollectPower : (S+1)^(dB+6)≤P := pow_le_pow_right' hbase (by omega)
  have hcallPower : (S+1)^(dI+1)≤P := pow_le_pow_right' hbase (by omega)
  have hcollect := (TreeWordLocalCollection.clock_polynomial b T count n CB dB S hn).trans
    (Nat.mul_le_mul_left (TreeWordLocalCollection.coefficient b T count CB) hcollectPower)
  have htuple : b*(20*(S+1)+1)+1≤(21*b+1)*P := by
    have ha := Nat.mul_le_mul_left (20*b) hlin
    have hb := Nat.mul_le_mul_left b hone
    nlinarith
  have hi := Nat.mul_le_mul_left 40 hlin
  have hM := Nat.mul_le_mul_left (203+200*CI) hcallPower
  unfold clock TreeWordInstallerCall.clock TreeWordOriginalCall.clock coefficient
  change _ ≤ (TreeWordLocalCollection.coefficient b T count CB+100*b+1000+200*CI)*P
  nlinarith

theorem program_finite {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (backend installer : Machine) (T : Tree Nat) (sources : List (TreeWordCorrection.EditSource K))
    (locals anchors : Fin (K+1)) :
    Finite (Control (program l loop backend installer T sources locals anchors)) := by
  letI := TreeWordLocalCollection.programFintype l loop backend T sources locals
  infer_instance

@[instance_reducible] noncomputable def programFintype {K b : Nat} (l : TreeWordClasses.Layout K b)
    (loop : Fin 3 → Fin (K+1)) (backend installer : Machine) (T : Tree Nat)
    (sources : List (TreeWordCorrection.EditSource K)) (locals anchors : Fin (K+1)) :
    Fintype (Control (program l loop backend installer T sources locals anchors)) := by
  haveI : Finite (Control (program l loop backend installer T sources locals anchors)) :=
    program_finite l loop backend installer T sources locals anchors
  exact Fintype.ofFinite _

end QuartetApprox.TreeWordCandidate
