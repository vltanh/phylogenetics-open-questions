module
public import QuartetApprox.TreeWordFlag
@[expose] public section
namespace QuartetApprox.TreeWordMaskLeaf
open WordProgram
open TreeWordRelabel (unary)

def readSlots : Fin 2 → Fin 12 := ![0,8]
def compareSlots (q : Fin 12) : Fin 5 → Fin 12 := ![8,q,9,10,11]

theorem readSlots_injective : Function.Injective readSlots := by decide
theorem compareSlots_one : Function.Injective (compareSlots 1) := by decide
theorem compareSlots_two : Function.Injective (compareSlots 2) := by decide
theorem compareSlots_three : Function.Injective (compareSlots 3) := by decide

def hit (x y : Nat) (flag : Fin 12) (r : RegisterFile 11) : RegisterFile 11 :=
  if x=y then Function.update r flag (true::r flag) else r

@[simp] theorem hit_frame (x y : Nat) (flag j : Fin 12) (r : RegisterFile 11) (hne : j≠flag) :
    hit x y flag r j=r j := by
  by_cases hxy : x=y <;> simp [hit,hxy,Function.update_of_ne hne]

theorem hit_update (x y : Nat) (flag i : Fin 12) (r : RegisterFile 11) (word : List Bool)
    (hne : flag≠i) : Function.update (hit x y flag r) i word=hit x y flag (Function.update r i word) := by
  by_cases hxy : x=y
  · funext j
    by_cases hji : j=i
    · subst j
      simp [hit,hxy,Function.update,hne,Ne.symm hne]
    · by_cases hjf : j=flag
      · subst j
        simp [hit,hxy,Function.update,hne,Ne.symm hne]
      · simp [hit,hxy,Function.update,hji,hjf,hne]
  · simp [hit,hxy]

def readProgram := TreeWordLeaf.program.mapRegisters readSlots
def compareProgram (q flag : Fin 12) := TreeWordFlag.equalProgram (compareSlots q) flag 0
def lastProgram := sequence (compareProgram 3 7) (clearProgram (8 : Fin 12))
def middleProgram := sequence (compareProgram 2 6) lastProgram
def afterRead := sequence (compareProgram 1 5) middleProgram
def program := sequence readProgram afterRead

def clock (x a b c : Nat) : Nat :=
  2*x+2+TreeWordFlag.equalClock x a+TreeWordFlag.equalClock x b+TreeWordFlag.equalClock x c+(x+2)+4

def resultRegisters (r : RegisterFile 11) (x a b c : Nat) (tail : List Bool) : RegisterFile 11 :=
  hit x c 7 (hit x b 6 (hit x a 5 (Function.update r 0 tail)))

theorem equal_call (q flag : Fin 12) (hi : Function.Injective (compareSlots q))
    (x y : Nat) (r : RegisterFile 11)
    (hlabel : r 8=unary x) (hquery : r q=unary y) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ final, (compareProgram q flag).eval (TreeWordFlag.equalClock x y)
      ⟨(compareProgram q flag).start,r⟩=some final ∧ final.registers=hit x y flag r := by
  apply TreeWordFlag.eval_equalProgram (compareSlots q) hi flag 0 x y r
  · simpa [compareSlots,unary] using hlabel
  · simpa [compareSlots,unary] using hquery
  · simpa [compareSlots] using h9
  · simpa [compareSlots] using h10
  · simpa [compareSlots] using h11

/-- Read a literal unary leaf field and count its matches with three saved
query labels, preserving the source suffix and clearing all leaf/comparison work. -/
theorem eval_leaf (x a b c : Nat) (tail : List Bool) (r : RegisterFile 11)
    (input : r 0=unary x++false::tail) (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ final, program.eval (clock x a b c) ⟨program.start,r⟩=some final ∧
      final.registers=resultRegisters r x a b c tail := by
  let r0 := Function.update (Function.update r (0 : Fin 12) tail) (8 : Fin 12) (unary x)
  have hread : readProgram.eval (2*x+2) ⟨readProgram.start,r⟩=some ⟨.halt,r0⟩ := by
    exact TreeWordLeaf.eval_read_saved readSlots readSlots_injective r x tail
      (by simpa [readSlots] using input) (by simpa [readSlots] using h8)
  obtain ⟨⟨q1,s1⟩,hfirst,hs1⟩ := equal_call 1 5 compareSlots_one x a r0
    (by simp [r0]) (by simpa [r0,Function.update] using ha)
    (by simpa [r0,Function.update] using h9) (by simpa [r0,Function.update] using h10)
    (by simpa [r0,Function.update] using h11)
  dsimp only at hs1
  subst s1
  let r1 := hit x a 5 r0
  obtain ⟨⟨q2,s2⟩,hsecond,hs2⟩ := equal_call 2 6 compareSlots_two x b r1
    (by simp [r1,r0,Function.update]) (by simpa [r1,r0,Function.update] using hb)
    (by simpa [r1,r0,Function.update] using h9) (by simpa [r1,r0,Function.update] using h10)
    (by simpa [r1,r0,Function.update] using h11)
  dsimp only at hs2
  subst s2
  let r2 := hit x b 6 r1
  obtain ⟨⟨q3,s3⟩,hthird,hs3⟩ := equal_call 3 7 compareSlots_three x c r2
    (by simp [r2,r1,r0,Function.update]) (by simpa [r2,r1,r0,Function.update] using hc)
    (by simpa [r2,r1,r0,Function.update] using h9) (by simpa [r2,r1,r0,Function.update] using h10)
    (by simpa [r2,r1,r0,Function.update] using h11)
  dsimp only at hs3
  subst s3
  let r3 := hit x c 7 r2
  have hclear : (clearProgram (8 : Fin 12)).eval (x+2) ⟨false,r3⟩=
      some ⟨true,Function.update r3 8 []⟩ := by
    have hreg : r3 8=unary x := by simp [r3,r2,r1,r0,Function.update]
    simpa only [hreg,TreeWordRelabel.unary_length] using eval_clearProgram (8 : Fin 12) r3
  have hlast := sequence_eval (compareProgram 3 7) (clearProgram (8 : Fin 12)) _ _ _ _ _ hthird hclear
  have hmiddle := sequence_eval (compareProgram 2 6) lastProgram _ _ _ _ _ hsecond hlast
  have hafter := sequence_eval (compareProgram 1 5) middleProgram _ _ _ _ _ hfirst hmiddle
  have hall := sequence_eval readProgram afterRead _ _ _ _ _ hread hafter
  have hclock : (2*x+2)+(TreeWordFlag.equalClock x a+(TreeWordFlag.equalClock x b+
      (TreeWordFlag.equalClock x c+(x+2)+1)+1)+1)+1=clock x a b c := by dsimp [clock]; omega
  rw [hclock] at hall
  have hfinal : Function.update r3 (8 : Fin 12) []=resultRegisters r x a b c tail := by
    dsimp only [r3,r2,r1]
    rw [hit_update x c 7 8 _ [] (by decide),hit_update x b 6 8 _ [] (by decide),hit_update x a 5 8 _ [] (by decide)]
    have hbase : Function.update r0 (8 : Fin 12) []=Function.update r 0 tail := by
      simp only [r0,Function.update_idem]
      funext j
      by_cases hj : j=8
      · subst j
        simp [Function.update,h8]
      · simp [Function.update,hj]
    rw [hbase]
    rfl
  rw [hfinal] at hall
  refine ⟨⟨.second (.second (.second (.second true))),resultRegisters r x a b c tail⟩,?_,rfl⟩
  have hstart : program.start=.first readProgram.start := rfl
  rw [hstart]
  simpa only [WordConfig.mapState,program] using hall

theorem clock_bound (x a b c : Nat) : clock x a b c≤200*(x+a+b+c+1) := by
  have h1 := TreeWordFlag.equalClock_bound x a
  have h2 := TreeWordFlag.equalClock_bound x b
  have h3 := TreeWordFlag.equalClock_bound x c
  dsimp [clock]
  omega

end QuartetApprox.TreeWordMaskLeaf
