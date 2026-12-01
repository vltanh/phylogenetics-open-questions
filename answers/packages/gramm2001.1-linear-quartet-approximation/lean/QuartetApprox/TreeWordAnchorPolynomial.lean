module
public import QuartetApprox.TreeWordAnchorProgram
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

theorem evaluateClock_polynomial (C d S : Nat) :
    evaluateClock C d S≤ (13000+200*C)*(S+1)^(d+7) := by
  let x := S+1
  let q := x^(d+7)
  have hx : 1≤ x := by dsimp [x]; omega
  have hq : 1≤ q := Nat.one_le_pow _ _ hx
  have hxq : x≤ q := by simpa only [pow_one] using pow_le_pow_right' hx (show 1≤ d+7 by omega)
  have h5 : x^(d+5)≤ q := pow_le_pow_right' hx (by omega)
  have h7 : x^7≤ q := pow_le_pow_right' hx (by omega)
  have hmain := Nat.mul_le_mul_left (1300+200*C) h5
  have hscore := Nat.mul_le_mul_left 11300 h7
  have hlinear := Nat.mul_le_mul_left 20 hxq
  dsimp only [evaluateClock,AnchorCandidateMachine.polyClock,TreeWordScore.clock]
  change _≤ (13000+200*C)*q
  dsimp only [x] at hmain hscore hlinear
  nlinarith

theorem bodyClock_polynomial (C d S : Nat) :
    bodyClock C d S≤ (14000+200*C)*(S+1)^(d+7) := by
  have he := evaluateClock_polynomial C d S
  have hx : 1≤ S+1 := by omega
  have hq : 1≤ (S+1)^(d+7) := Nat.one_le_pow _ _ hx
  have hxq : S+1≤ (S+1)^(d+7) := by simpa only [pow_one] using pow_le_pow_right' hx (show 1≤ d+7 by omega)
  have hlinear := Nat.mul_le_mul_left 100 hxq
  dsimp only [bodyClock,TreeWordMinimum.clock]
  nlinarith

theorem loopClock_polynomial (C d S : Nat) :
    loopClock C d S≤ (15000+200*C)*(S+1)^(d+8) := by
  let q := (S+1)^(d+7)
  let p := (S+1)^(d+8)
  have hx : 1≤ S+1 := by omega
  have hq : 1≤ q := Nat.one_le_pow _ _ hx
  have hp : 1≤ p := Nat.one_le_pow _ _ hx
  have hb := bodyClock_polynomial C d S
  have hbp : bodyClock C d S+15≤ (14015+200*C)*q := by
    change 1≤ (S+1)^(d+7) at hq
    dsimp only [q]
    nlinarith
  have hm := Nat.mul_le_mul (show S≤ S+1 by omega) hbp
  have hpower : (S+1)*q=p := by dsimp only [q,p]; rw [show d+8=(d+7)+1 by omega,pow_succ]; ring
  have heq : (S+1)*((14015+200*C)*q)=(14015+200*C)*p := by rw [← hpower]; ring
  rw [heq] at hm
  dsimp only [loopClock]
  change _≤ (15000+200*C)*p
  nlinarith

theorem wholeClock_polynomial (C d S : Nat) :
    wholeClock C d S≤ (30000+400*C)*(S+1)^(d+8) := by
  let p := (S+1)^(d+8)
  have hx : 1≤ S+1 := by omega
  have hp : 1≤ p := Nat.one_le_pow _ _ hx
  have hxP : S+1≤ p := by simpa only [pow_one] using pow_le_pow_right' hx (show 1≤ d+8 by omega)
  have hqP : (S+1)^(d+7)≤ p := pow_le_pow_right' hx (by omega)
  have he := (evaluateClock_polynomial C d S).trans (Nat.mul_le_mul_left (13000+200*C) hqP)
  have hl := loopClock_polynomial C d S
  have hlinear := Nat.mul_le_mul_left 50 hxP
  dsimp only [wholeClock,prefixClock]
  change _≤ (30000+400*C)*p
  dsimp only [p] at *
  nlinarith

def wordConstant (C d : Nat) : Nat := (30000+400*C)*4^(d+8)
def wordDegree (d : Nat) : Nat := 2*(d+8)

theorem wholeClock_input_polynomial (C d L : Nat) :
    wholeClock C d (wordBound L)≤ wordConstant C d*(L+1)^(wordDegree d) := by
  have hx : 1≤ L+1 := by omega
  have hs : wordBound L+1≤ 4*(L+1)^2 := by
    have hp : 1≤ (L+1)^2 := Nat.one_le_pow _ _ hx
    dsimp only [wordBound]
    nlinarith
  have hpower := Nat.pow_le_pow_left hs (d+8)
  have hpoly := wholeClock_polynomial C d (wordBound L)
  have hm := Nat.mul_le_mul_left (30000+400*C) hpower
  calc
    _ ≤ (30000+400*C)*(4*(L+1)^2)^(d+8) := hpoly.trans hm
    _ = _ := by
      simp only [wordConstant,wordDegree,mul_pow,← pow_mul]
      ring

end QuartetApprox.TreeWordAnchor
