module
public import LinkedNeutrality.Example
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

private def kernel (f w r : ℝ) :=
  let v := (2*f-1)^2*w
  let z := (1+w*(1-4*r*f*(1-f)))/2
  let t := 1-z
  let q := (t^2+v+z^2)/2
  let g := (t^3+z^3+3*v*z)/4
  let h := (t^4+v^2+6*v*z^2+z^4)/8
  180471*4*(g-h)-(607483-180471)*3*(q^2-h)

private def value (m : ℕ) (w r : ℝ) :=
  ∑ i ∈ range (m+1), (Nat.choose m i : ℝ) * kernel ((i:ℝ)/m) w r / 2^m

set_option maxHeartbeats 4000000 in
private theorem reduce (f u r : ℝ) :
    kernel f ((1-2*u)^2) r =
      180471*grouped both f u r - 607483*grouped endPair f u r := by
  unfold kernel grouped both endPair sidePair sameBits offBits margin
  ring

set_option maxHeartbeats 8000000 in
private theorem cert2 (x y : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ 1-x)
    (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) :
    0 ≤ value 2 ((36+13*x)/64) ((4-3*y)/8) := by
  have eq : value 2 ((36+13*x)/64) ((4-3*y)/8) =
    (35362050342912*x^0*(1-x)^4*y^0*(1-y)^4 +
      145616778362880*x^0*(1-x)^4*y^1*(1-y)^3 +
      224084783702016*x^0*(1-x)^4*y^2*(1-y)^2 +
      151150084411392*x^0*(1-x)^4*y^3*(1-y)^1 +
      37016775740160*x^0*(1-x)^4*y^4*(1-y)^0 +
      182673197432832*x^1*(1-x)^3*y^0*(1-y)^4 +
      748301140033536*x^1*(1-x)^3*y^1*(1-y)^3 +
      1143726609162240*x^1*(1-x)^3*y^2*(1-y)^2 +
      764437019676672*x^1*(1-x)^3*y^3*(1-y)^1 +
      184687309062912*x^1*(1-x)^3*y^4*(1-y)^0 +
      314332831260672*x^2*(1-x)^2*y^0*(1-y)^4 +
      1283813796323328*x^2*(1-x)^2*y^1*(1-y)^3 +
      1951404614489088*x^2*(1-x)^2*y^2*(1-y)^2 +
      1290721129815552*x^2*(1-x)^2*y^3*(1-y)^1 +
      305426598782496*x^2*(1-x)^2*y^4*(1-y)^0 +
      215148254392320*x^3*(1-x)^1*y^0*(1-y)^4 +
      876865635667968*x^3*(1-x)^1*y^1*(1-y)^3 +
      1324058409312768*x^3*(1-x)^1*y^2*(1-y)^2 +
      861799526847744*x^3*(1-x)^1*y^3*(1-y)^1 +
      196399735871280*x^3*(1-x)^1*y^4*(1-y)^0 +
      47849511156480*x^4*(1-x)^0*y^0*(1-y)^4 +
      194579071978752*x^4*(1-x)^0*y^1*(1-y)^3 +
      290431583191584*x^4*(1-x)^0*y^2*(1-y)^2 +
      182972906775504*x^4*(1-x)^0*y^3*(1-y)^1 +
      38230055350443*x^4*(1-x)^0*y^4*(1-y)^0)/4294967296 := by
    norm_num [value, kernel, sum_range_succ,Nat.choose]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 8000000 in
private theorem cert3 (x y : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ 1-x)
    (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) :
    0 ≤ value 3 ((36+13*x)/64) ((4-3*y)/8) := by
  have eq : value 3 ((36+13*x)/64) ((4-3*y)/8) =
    (12976908051456*x^0*(1-x)^4*y^1*(1-y)^3 +
      36704510719488*x^0*(1-x)^4*y^2*(1-y)^2 +
      33130506221568*x^0*(1-x)^4*y^3*(1-y)^1 +
      9200734894080*x^0*(1-x)^4*y^4*(1-y)^0 +
      29692898486784*x^1*(1-x)^3*y^0*(1-y)^4 +
      176040965212416*x^1*(1-x)^3*y^1*(1-y)^3 +
      336627347375232*x^1*(1-x)^3*y^2*(1-y)^2 +
      256565419494912*x^1*(1-x)^3*y^3*(1-y)^1 +
      65185442810496*x^1*(1-x)^3*y^4*(1-y)^0 +
      82389991612032*x^2*(1-x)^2*y^0*(1-y)^4 +
      421814180045376*x^2*(1-x)^2*y^1*(1-y)^3 +
      741675087564768*x^2*(1-x)^2*y^2*(1-y)^2 +
      532485905412096*x^2*(1-x)^2*y^3*(1-y)^1 +
      127987751876256*x^2*(1-x)^2*y^4*(1-y)^0 +
      72857255234400*x^3*(1-x)^1*y^0*(1-y)^4 +
      355161403865520*x^3*(1-x)^1*y^1*(1-y)^3 +
      599909513310072*x^3*(1-x)^1*y^2*(1-y)^2 +
      412169334008544*x^3*(1-x)^1*y^3*(1-y)^1 +
      92524794036696*x^3*(1-x)^1*y^4*(1-y)^0 +
      20040816200600*x^4*(1-x)^0*y^0*(1-y)^4 +
      95870234877896*x^4*(1-x)^0*y^1*(1-y)^3 +
      157192903320636*x^4*(1-x)^0*y^2*(1-y)^2 +
      102312459895544*x^4*(1-x)^0*y^3*(1-y)^1 +
      20255089215038*x^4*(1-x)^0*y^4*(1-y)^0)/3057647616 := by
    norm_num [value, kernel, sum_range_succ,Nat.choose]
    ring
  rw [eq]
  positivity


theorem rectangle_bound (m : ℕ) (u r : ℝ) (hm : m = 2 ∨ m = 3)
    (hu : u ∈ Set.Icc (1/16:ℝ) (1/8)) (hr : r ∈ Set.Icc (1/8:ℝ) (1/2)) :
    607483 * sampleTwo endPair m u r ≤ 180471 * sampleTwo both m u r := by
  let x := (64*(1-2*u)^2-36)/13
  let y := (4-8*r)/3
  have hx : 0 ≤ x := by unfold x; nlinarith [hu.2]
  have hx' : 0 ≤ 1-x := by unfold x; nlinarith [hu.1,hu.2]
  have hy : 0 ≤ y := by unfold y; linarith [hr.2]
  have hy' : 0 ≤ 1-y := by unfold y; linarith [hr.1]
  have pos : 0 ≤ value m ((1-2*u)^2) r := by
    have t : 0 ≤ value m ((36+13*x)/64) ((4-3*y)/8) := by
      rcases hm with rfl | rfl
      · exact cert2 x y hx hx' hy hy'
      · exact cert3 x y hx hx' hy hy'
    rwa [show (36+13*x)/64 = (1-2*u)^2 by unfold x; ring,
         show (4-3*y)/8 = r by unfold y; ring] at t
  rw [← sub_nonneg]
  convert pos using 1
  unfold sampleTwo value
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [reduce]
  ring

end LinkedNeutrality
