module
public import QuartetApprox.TreeWordAnchorPolynomial
public import QuartetApprox.MachineExact
@[expose] public section
namespace QuartetApprox
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def anchoredFactor (f : Nat → ℚ) (n : Nat) : ℚ :=
  if n<4 then 1 else 1+4*((n:ℚ)-3)*(1+f (n-1))/n

theorem anchoredFactor_ge_one (f : Nat → ℚ) (hf : ∀ n,1≤ f n) :
    ∀ n,1≤ anchoredFactor f n := by
  intro n
  by_cases hn : n<4
  · simp [anchoredFactor,hn]
  · have hnQ : (4 : ℚ)≤ n := by exact_mod_cast (show 4≤ n by omega)
    have hnonneg : (0 : ℚ)≤ 4*((n:ℚ)-3)*(1+f (n-1))/(n:ℚ) := by
      have hfn := hf (n-1)
      apply div_nonneg
      · apply mul_nonneg
        · apply mul_nonneg (by norm_num)
          linarith
        · linarith
      · linarith
    simpa only [anchoredFactor,hn,ite_false] using (show (1 : ℚ)≤1+4*((n:ℚ)-3)*(1+f (n-1))/(n:ℚ) by linarith)

/-- The source anchored approximation theorem in the original uniform
finite-state tape-machine model. All preprocessing, supplied-machine
calls, scoring, selection and tape simulation have concrete executions. -/
theorem actual_anchored_approx (f : Nat → ℚ) (hf : ∀ n,1≤ f n) (rooted : polyApprox 3 f) :
    polyApprox 4 (fun n => if n<4 then 1 else 1+4*((n:ℚ)-3)*(1+f (n-1))/n) := by
  classical
  obtain ⟨M,C,d,hM⟩ := rooted
  let P := TreeWordAnchor.program M
  letI := TreeWordAnchor.programFintype M
  let W := TreeWordAnchor.wordConstant C d
  let D := TreeWordAnchor.wordDegree d
  apply polyApprox_of_eventually 4 (anchoredFactor f) (anchoredFactor_ge_one f hf) 4 P.machine
    (compilerConstant 65 W) (2*D+2)
  intro n hn hnPositive data
  have hrootPositive : 0< n-1 := by omega
  let R : Nat → Tree Nat := fun a => Classical.choose (hM (n-1) hrootPositive (normalizedAnchorData a data))
  have hR (a : Nat) := Classical.choose_spec (hM (n-1) hrootPositive (normalizedAnchorData a data))
  have valid : ∀ a,a< n → onLabels (n-1) (R a) := fun a _ => (hR a).1
  have exec : ∀ a,a< n → executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode (R a))
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d) := fun a _ => (hR a).2.1
  let L := (inputCode 4 n data).length
  let S := TreeWordAnchor.wordBound L
  have inputSize : (inputCode 4 n data).length≤ S := TreeWordAnchor.wordBound_input L
  have codeSize : ∀ a,a< n → (outputCode (anchorCandidate a (R a))).length≤ S := by
    intro a ha
    exact TreeWordAnchor.tree_code_bound n data (anchorCandidate a (R a))
      (expanded_tree_valid n a ha (R a) (valid a ha))
  have hprogram := TreeWordAnchor.program_runs M n C d S hnPositive data R inputSize valid exec codeSize
  have hbudget := TreeWordAnchor.wholeClock_input_polynomial C d L
  obtain ⟨out,he,best,hbest,hminimal,houtput⟩ := hprogram.mono hbudget
  have hrun : P.run (W*((inputCode 4 n data).length+1)^D) (P.initialConfig (inputCode 4 n data))=
      some (outputCode (anchorCandidate best (R best))) := by
    rw [run_eq_eval]
    change ((TreeWordAnchor.program M).eval
      (TreeWordAnchor.wordConstant C d*((inputCode 4 n data).length+1)^(TreeWordAnchor.wordDegree d))
      ⟨(TreeWordAnchor.program M).start,initialRegisters (inputCode 4 n data)⟩).map
      (fun final => final.registers 0)=some (outputCode (anchorCandidate best (R best)))
    rw [he]
    simp only [Option.map_some,houtput]
  have htape := WordProgram.executes_poly P (inputCode 4 n data)
    (outputCode (anchorCandidate best (R best))) W D hrun
  have happrox := anchor_family_bound n hn (f (n-1)) (hf (n-1)) data R
    (fun a ha => valid a (Finset.mem_range.mp ha))
    (fun a ha => (hR a).2.2) best (Finset.mem_range.mpr hbest)
    (fun a ha => hminimal a (Finset.mem_range.mp ha))
  refine ⟨anchorCandidate best (R best),happrox.1,htape,?_⟩
  intro u hu
  simpa only [anchoredFactor,show ¬n<4 from by omega,ite_false] using happrox.2 u hu

end QuartetApprox
