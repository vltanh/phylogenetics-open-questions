module
public import QuartetApprox.MachineWordCallFresh
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.TreeWordOriginalCall
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def program {K : Nat} (M : Machine) (slot : Fin 4 → Fin (K+1)) := (MachineCall.program M).mapRegisters slot
def clock (C d S : Nat) := (203+200*C)*(S+1)^(d+1)

/-- Call the original finite tape transition table through four literal
word registers, clearing old scratch words and preserving all caller data. -/
theorem runs_call {K : Nat} (M : Machine) (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (input output : List Bool) (C d S : Nat) (r : RegisterFile K)
    (exec : executes M input output (C*(input.length+1)^d)) (word : r (slot 0)=input)
    (inputSize : input.length ≤ S) (outputSize : output.length ≤ S) (small : WordBound S r) :
    (program M slot).Runs (clock C d S) r (fun final =>
      final (slot 0)=output ∧ (∀ i : Fin 4,i≠0 → final (slot i)=[]) ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  have he := MachineCall.eval_call_frame_fresh M slot hi input output _ exec r word
  let final : RegisterFile K := Function.extend slot (initialRegisters output) r
  have hf (i : Fin 4) : final (slot i)=initialRegisters output i := hi.extend_apply _ _ i
  have hr : (program M slot).Runs
      ((r (slot 1)).length+(r (slot 2)).length+(r (slot 3)).length+
        200*(input.length+C*(input.length+1)^d+1)) r (fun final =>
          final (slot 0)=output ∧ (∀ i : Fin 4,i≠0 → final (slot i)=[]) ∧ WordBound S final ∧
          ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
    refine ⟨⟨.halt,final⟩,he,?_,?_,?_,?_⟩
    · simpa only [initialRegisters,ite_true] using hf 0
    · intro i hi0
      simpa only [initialRegisters,hi0,ite_false] using hf i
    · intro j
      change (final j).length ≤ S
      by_cases hj : ∃ i,slot i=j
      · obtain ⟨i,rfl⟩ := hj
        rw [hf]
        by_cases hi0 : i=0
        · subst i; simpa only [initialRegisters,ite_true] using outputSize
        · simp only [initialRegisters,hi0,ite_false,List.length_nil]; omega
      · rw [show final j=r j from Function.extend_apply' _ _ _ hj]
        exact small j
    · intro j hj
      exact Function.extend_apply' _ _ _ hj
  apply hr.mono
  have h1 := small (slot 1)
  have h2 := small (slot 2)
  have h3 := small (slot 3)
  have hp : (input.length+1)^d ≤ (S+1)^d := Nat.pow_le_pow_left (by omega) d
  have hpC := Nat.mul_le_mul_left C hp
  have hpower : 1 ≤ (S+1)^d := Nat.one_le_pow d (S+1) (by omega)
  have hlinear : S+1 ≤ (S+1)^(d+1) := by
    simpa only [pow_succ,Nat.one_mul] using Nat.mul_le_mul_right (S+1) hpower
  have hprev : (S+1)^d ≤ (S+1)^(d+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hA := Nat.mul_le_mul_left 203 hlinear
  have hB := Nat.mul_le_mul_left (200*C) hprev
  unfold clock
  nlinarith

end QuartetApprox.TreeWordOriginalCall
