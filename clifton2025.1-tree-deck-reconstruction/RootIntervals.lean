module
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section
namespace TreeReconstruction

private theorem previous_row {B h : ℕ} (hi : h < B) :
    B * (B-1).choose h = (B-h)*B.choose h := by
  have eq := Nat.add_one_mul_choose_eq (B-1) (B-1-h)
  rw [Nat.choose_symm (by omega : h≤B-1),show B-1+1=B by omega,
    show B-1-h+1=B-h by omega,Nat.choose_symm (by omega : h≤B)] at eq
  simpa only [Nat.mul_comm (B-h) (B.choose h)] using eq

private theorem upper_step {n k d a:ℕ} (nd:n=k+d) (reserve:3*d+2≤n)
    (apos:0<a) (live:a≤d) :
    (a+1)*(n-(a+1)).choose (k-1) + (n-(a+1)).choose k < a*(n-a).choose (k-1) := by
  let B := n-a
  let h := k-1
  have Bdef : B+a=n := by dsimp [B];omega
  have hdef : h+1=k := by dsimp [h];omega
  have room : h<B := by omega
  have prev := previous_row room
  let small := (B-1).choose h
  let big := B.choose h
  have bpos : 0<big := Nat.choose_pos room.le
  have step := Nat.choose_succ_right_eq (B-1) h
  have high : (B-1).choose k≤small := by
    have sh : B-1-h ≤ h+1 := by omega
    have x := Nat.mul_le_mul_left small sh
    change (B-1).choose h*(B-1-h) ≤ (B-1).choose h*(h+1) at x
    rw [←step,hdef] at x
    exact Nat.le_of_mul_le_mul_right x (by omega)
  have size : (a+2)*(B-h)<a*B := by
    have v : B = B-h+h := by omega
    have hkb : k≤a*k := by simpa using Nat.mul_le_mul_right k (show 1≤a by omega)
    have base : a*(h+1)+a > 2*d+2 := by rw [hdef];omega
    rw [v] at ⊢
    have cancel : B-h+h-h=B-h := by omega
    rw [cancel]
    nlinarith only [base,Bdef,nd,hdef,v]
  have scale := Nat.mul_lt_mul_of_pos_right size bpos
  have reduced : (a+2)*small<a*big := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    calc
      (a+2)*small*B = (a+2)*(B*small) := by ring
      _ = (a+2)*((B-h)*big) := by rw [show B*small=(B-h)*big from prev]
      _ < a*big*B := by nlinarith only [scale]
  change (a+1)*(n-(a+1)).choose h + (n-(a+1)).choose k < a*big
  rw [show n-(a+1)=B-1 by dsimp [B];omega]
  change (a+1)*small+_ < _
  nlinarith only [reduced,high]

private theorem live_separation {n k d:ℕ} (nd:n=k+d) (res:3*d+2≤n) (a c:ℕ)
    (pos:0<a) (less:a<c) (active:c≤d+1) :
    c*(n-c).choose (k-1)+(n-c).choose k < a*(n-a).choose (k-1) := by
  induction c with
  | zero => omega
  | succ c ih =>
    have near := upper_step nd res (show 0<c by omega) (show c≤d by omega)
    by_cases eq:a=c
    · simpa only [eq] using near
    · have earlier := ih (by omega) (by omega)
      omega

/-- The possible root histogram counts for distinct smaller daughter sizes
occupy disjoint intervals, including the zero-count range past the sample budget. -/
theorem root_interval_separated {n k d a c : ℕ} (nd : n=k+d) (reserve : 3*d+2≤n)
    (apos : 0<a) (order : a<c) (aLive : a≤d+1) (_cRoot : c≤n-c) :
    c*(n-c).choose (k-1)+(n-c).choose k < a*(n-a).choose (k-1) := by
  by_cases active:c≤d+1
  · exact live_separation nd reserve a c apos order active
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-c<k-1),Nat.choose_eq_zero_of_lt (by omega : n-c<k)]
    simpa using Nat.mul_pos apos (Nat.choose_pos (by omega : k-1≤n-a))

private theorem rising {B j : ℕ} (low : 2*j+1 < B) : B.choose j < B.choose (j+1) := by
  have eq := Nat.choose_succ_right_eq B j
  have x := Nat.mul_lt_mul_of_pos_left (show j+1<B-j by omega) (Nat.choose_pos (by omega : j≤B))
  rw [←eq] at x
  exact Nat.lt_of_mul_lt_mul_right x

private theorem rising_to {B a b:ℕ} (lt:a<b) (small:2*b≤B) : B.choose a<B.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have x := rising (B:=B) (j:=b) (by omega)
    by_cases eq : a=b
    · simpa only [eq] using x
    · exact (ih (by omega) (by omega)).trans x

theorem root_majority {n k d a : ℕ} (nd : n=k+d) (reserve : 3*d+2≤n)
    (apos : 0<a) (small:a≤d) : (n-a).choose k < (n-a).choose (k-a) := by
  have left := Nat.choose_symm (by omega : k≤n-a)
  have right := Nat.choose_symm (by omega : k-a≤n-a)
  rw [←left,←right,show n-a-k=d-a by omega,show n-a-(k-a)=d by omega]
  exact rising_to (by omega) (by omega)

end TreeReconstruction
