module
public import GroupElimination.Principles
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GroupElimination

@[simp] theorem fac_zero : fac 0 = 1 := by simp [fac]
theorem fac_succ (n : ℕ) : fac (n+1) = (n+1) * fac n := by simp [fac, Nat.factorial_succ]
theorem fac_pos (n : ℕ) : 0 < fac n := by unfold fac; exact_mod_cast Nat.factorial_pos n
theorem fac_ne (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

theorem choose_fac {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ) * fac k * fac (n-k) = fac n := by
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

def yule : Weights where
  q i j := 6 * fac (i+1) * fac (j+1) / fac (i+j+3)
  unit := by norm_num [fac, Nat.factorial]
  symm i j := by rw [Nat.add_comm i j]; ring
  nonneg i j := by have := fac_pos (i+1); have := fac_pos (j+1); have := fac_pos (i+j+3); positivity
  pascal i j := by
    rw [show i+1+j+3 = (i+j+3)+1 by omega, show i+(j+1)+3 = (i+j+3)+1 by omega,
      fac_succ (i+j+3), fac_succ (i+1), fac_succ (j+1)]
    push_cast
    field_simp [fac_ne]
    ring

theorem yule_scale (n : ℕ) : scale yule n = 3 * ((n : ℝ)+1) / (n+3) := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    rw [scale, ih]
    change _ + 6 * fac 1 * fac ((n+1)+1) / fac (0+(n+1)+3) = _
    simp only [Nat.zero_add]
    rw [show n+1+3 = (n+1+1)+1+1 by omega, fac_succ (n+1+1+1), fac_succ (n+1+1)]
    rw [show fac 1 = 1 by norm_num [fac,Nat.factorial]]
    push_cast
    field_simp [fac_ne]
    ring

theorem yule_split {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    split yule a b = 2 * fac a * fac b / (((a:ℝ)+b-1) * fac (a+b)) := by
  have hab : 2 ≤ a+b := by omega
  simp only [split, weight, yule_scale]
  change (6 * fac (a-1+1) * fac (b-1+1) / fac ((a-1)+(b-1)+3)) / _ = _
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, show a-1+(b-1)+3 = (a+b)+1 by omega,
    fac_succ, Nat.cast_sub hab]
  push_cast
  have h : 0 < (a:ℝ)+b-1 := by
    have h' : (1:ℝ) < a+b := by exact_mod_cast (by omega : 1 < a+b)
    linarith
  rw [show (a:ℝ)+b-2+1 = a+b-1 by ring, show (a:ℝ)+b-2+3 = a+b+1 by ring]
  field_simp [fac_ne, h.ne']
  ring

/-- Candidate clade on positive complement size; the zero complement has mass one. -/
def yuleClade (c s : ℕ) : ℝ := 2 * ((c:ℝ)+s) * fac c * fac s /
    ((c:ℝ) * (c+1) * fac (c+s))

private theorem yule_term {c n : ℕ} (hc : 0<c) (j : Fin n) :
    (n.choose j : ℝ) * split yule (c+j) (n-j) * yuleClade c j =
    (4 * fac c * fac n / ((c:ℝ)*(c+1)*((c:ℝ)+n-1)*fac (c+n))) * (c+j) := by
  have hn : 0 < n := by have := j.isLt; omega
  have hjn : j.val ≤ n := j.isLt.le
  have hsum : c+j.val+(n-j.val) = c+n := by omega
  rw [yule_split (by omega) (by omega), yuleClade, hsum, Nat.cast_sub hjn]
  push_cast
  have ch := choose_fac hjn
  have h1 : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h2 : 0 < (c:ℝ)+n-1 := by
    have : (1:ℝ) < c+n := by exact_mod_cast (by omega : 1<c+n)
    linarith
  rw [show (c:ℝ)+j+(n-j)-1=c+n-1 by ring, ← ch]
  field_simp [fac_ne, h1, h2.ne']
  ring

private theorem affine_sum (c n : ℕ) :
    (∑ i : Fin n, ((c:ℝ) + (i:ℕ) + 1)) = (n:ℝ)*c + (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring

theorem yule_clade {c n : ℕ} (hc : 0<c) (hn : 0<n) : clade yule c n = yuleClade c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [clade, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.add_zero, Nat.sub_zero, clade, mul_one]
    let A : ℝ := 4 * fac c * fac (s+1) /
      ((c:ℝ)*(c+1)*((c:ℝ)+(s+1:ℕ)-1)*fac (c+(s+1)))
    have hs : (∑ j : Fin s, (((s+1).choose j.succ : ℕ) : ℝ) *
        split yule (c+j.succ) (s+1-j.succ) * clade yule c j.succ) =
        A * ((s:ℝ)*c + (s:ℝ)*(s+1)/2) := by
      rw [← affine_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.succ i.succ.isLt (by simp)]
      simpa [A, add_assoc] using yule_term hc i.succ
    rw [hs, yule_split hc (by omega), yuleClade]
    dsimp [A]
    push_cast
    have hcp : (0:ℝ)<c := by exact_mod_cast hc
    rw [show (c:ℝ)+(s+1)-1=c+s by ring]
    field_simp [fac_ne, hcp.ne', (show 0 < (c:ℝ)+s by positivity).ne']
    ring

theorem yule_elimination : Elimination yule := by
  apply (elimination_iff_root _).mpr
  intro c i j hc hi hj
  unfold RootTest
  rw [yule_split hc (by omega), yule_split hi hj, yule_split (by omega) hj,
    yule_split hi (by omega), yule_clade hc hi, yule_clade hc hj, yule_clade hc (by omega)]
  unfold yuleClade
  rw [show c+i+j = c+(i+j) by omega, show i+(c+j) = c+(i+j) by omega]
  push_cast
  rw [show (c:ℝ)+i+j-1=c+(i+j)-1 by ring,show (i:ℝ)+(c+j)-1=c+(i+j)-1 by ring]
  have hcp : (0:ℝ)<c := by exact_mod_cast hc
  have hij : (1:ℝ) < i+j := by exact_mod_cast (by omega : 1 < i+j)
  have h1 : (i:ℝ)+j-1 ≠ 0 := by linarith
  have h2 : (c:ℝ)+(i+j)-1 ≠ 0 := by linarith
  field_simp [fac_ne,h1,h2,hcp.ne']
  ring

end GroupElimination
