module
public import QuartetApprox.TreeWordGlobalGuardRun
@[expose] public section
namespace QuartetApprox.TreeWordGlobalGuard
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

@[simp] theorem pairs_length (b : Nat) : (pairs b).length=b-1 := by simp only [pairs,List.length_map,List.length_finRange]
@[simp] theorem pairs_zero : pairs 0=[] := rfl
@[simp] theorem pairs_one : pairs 1=[] := rfl

/-- A standalone, uniform finite-control guard. Its actual terminal Bool
projection accepts exactly strictly increasing anchors, preserving every
register outside the three comparison work slots. -/
theorem eval_program {K b : Nat} (l : Layout K b) (h : WellFormed l) (anchor : Fin b → Nat)
    (S : Nat) (r : RegisterFile K) (small : WordBound S r)
    (words : ∀ i,r (l.anchor i)=unary (anchor i)) :
    ∃ final : WordConfig K (Control (program l)),
      (program l).eval (clock b S) ⟨(program l).start,r⟩=some final ∧
      (accepted l final.state=true ↔ StrictMono anchor) ∧
      WordBound S final.registers ∧ StreamFrame (writes l) final.registers r := by
  obtain ⟨final,he,correct,bound,frame⟩ := guard_eval l h (pairs b) (pair_distinct b) anchor S r small words
  have count : (pairs b).length≤b := by rw [pairs_length]; omega
  have clockBound : budget (pairs b).length S≤clock b S := by
    have hm := Nat.mul_le_mul_right (25*(S+1)+2) count
    unfold budget clock
    nlinarith [Nat.zero_le (b*S)]
  exact ⟨final,eval_larger (program l) _ _ _ _ he clockBound,correct.trans (pair_order_iff b anchor),bound,frame⟩

theorem program_finite {K b : Nat} (l : Layout K b) : Finite (Control (program l)) := by infer_instance
@[instance_reducible] noncomputable def programFintype {K b : Nat} (l : Layout K b) :
    Fintype (Control (program l)) := Fintype.ofFinite _

end QuartetApprox.TreeWordGlobalGuard
