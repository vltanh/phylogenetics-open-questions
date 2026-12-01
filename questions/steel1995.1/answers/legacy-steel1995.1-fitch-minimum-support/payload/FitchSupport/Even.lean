import FitchSupport.Recurrence
import FitchSupport.Mixing

namespace FitchSupport

theorem discount_exists (p : ℕ) (hp : 0<p) :
    ∃ q : ℝ, 0<q ∧ q<1 ∧ q^p+q^(p+1)=1 := by
  let F := fun x : ℝ => x^p+x^(p+1)
  have cont : Continuous F := (continuous_id.pow p).add (continuous_id.pow (p+1))
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (F 0) (F 1) by simp [F,zero_pow (by omega : p ≠ 0)])
  have ep : q ≠ 0 := by rintro rfl; simp [F,zero_pow (by omega : p ≠ 0)] at eq
  have eo : q ≠ 1 := by rintro rfl; simp [F] at eq
  exact ⟨q,lt_of_le_of_ne hq.1 ep.symm,lt_of_le_of_ne hq.2 eo,eq⟩

private def norm (q : ℝ) (f : ℕ → ℕ) (h : ℕ) := q^h*(f h : ℝ)

private theorem distribute {q : ℝ} {f : ℕ → ℕ} {h i j : ℕ} (hi : i≤h) (hj : j≤h) :
    q^i*norm q f (h-i) + q^j*norm q f (h-j) =
    q^h*((f (h-i):ℝ)+f (h-j)) := by
  simp only [norm,← mul_assoc,← pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,mul_add]

private theorem centered_avg {p f} (hp : 0<p) (L : Law (2*p) f) {q : ℝ} (hq : 0<q) (n : ℕ) :
    norm q f (n+p+1) ≤ q^p*norm q f (n+1) + q^(p+1)*norm q f n := by
  let d : Split (2*p) := ⟨p,p+1,hp,by omega,by omega⟩
  have hu := L.upper (n+p+1) (by omega) d
  change f (n+p+1) ≤ f (n+p+1-p)+f (n+p+1-(p+1)) at hu
  have D := distribute (q:=q) (f:=f) (h:=n+p+1) (i:=p) (j:=p+1) (by omega) (by omega)
  rw [show n+p+1-p=n+1 by omega,show n+p+1-(p+1)=n by omega] at D hu
  rw [D]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (pow_nonneg hq.le _)

private theorem sorted_split {p h f} (L : Law (2*p) f) (hh : 0<h) :
    ∃ i : ℕ, 0 < i ∧ i ≤ p ∧ f h=f (h-i)+f (h-(2*p+1-i)) := by
  obtain ⟨d,eq⟩ := L.attain h hh
  let i := min d.left d.right
  let j := max d.left d.right
  have lp := d.left_pos
  have rp := d.right_pos
  have bd := d.budget
  have ij : i+j=d.left+d.right := min_add_max _ _
  have ord : i≤j := min_le_max
  have hi : 0 < i := lt_min lp rp
  have eq' : f h=f (h-i)+f (h-j) := by
    rcases le_total d.left d.right with H|H
    · simpa [i,j,min_eq_left H,max_eq_right H] using eq
    · simpa [i,j,min_eq_right H,max_eq_left H, Nat.add_comm] using eq
  let D : Split (2*p) := ⟨i,2*p+1-i,hi,by omega,by omega⟩
  refine ⟨i,hi,by omega, le_antisymm (L.upper h hh D) ?_⟩
  rw [eq']
  exact Nat.add_le_add_left (L.mono (by omega)) _

private def gap (p : ℕ) (q : ℝ) := (1-q)*(q^p-q^(p+1))

private theorem gap_pos {q : ℝ} (hq : 0<q) (h1 : q<1) (p : ℕ) : 0<gap p q :=
  mul_pos (by linarith) (sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hq h1 (by omega)))

private theorem mass_gap {p i : ℕ} (hi : i<p) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (eq : q^p+q^(p+1)=1) : 1+gap p q ≤ q^i+q^(2*p+1-i) := by
  let d := p-i
  have D : i+d=p := by dsimp [d]; omega
  have D' : p+1+d=2*p+1-i := by dsimp [d]; omega
  have hd : q^d ≤ q := by simpa using
    (pow_le_pow_of_le_one hq.le h1.le (show 1≤d by dsimp [d]; omega))
  have H := pow_le_pow_of_le_one hq.le h1.le hi.le
  have H' := pow_lt_pow_right_of_lt_one₀ hq h1 (show p<p+1 by omega)
  have T := mul_le_mul (show 1-q ≤ 1-q^d by linarith)
    (show q^p-q^(p+1) ≤ q^i-q^(p+1) by linarith) (by linarith) (by linarith)
  have t₁ : q^i*q^d=q^p := by rw [←pow_add,D]
  have t₂ : q^(p+1)*q^d=q^(2*p+1-i) := by rw [←pow_add,D']
  unfold gap
  nlinarith

private theorem norm_bounds {p f} (hp : 0<p) (L : Law (2*p) f) {q : ℝ}
    (hq : 0<q) (h1 : q<1) (eq : q^p+q^(p+1)=1) (n : ℕ) :
    q^(2*p) ≤ norm q f n ∧ norm q f n ≤ f (2*p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2*p
    · have hlow := pow_le_pow_of_le_one hq.le h1.le small
      have hone : 1 ≤ f n := L.initial ▸ L.mono (Nat.zero_le n)
      have hone' : (1:ℝ) ≤ f n := by exact_mod_cast hone
      have hmx : (f n : ℝ) ≤ f (2*p) := by exact_mod_cast L.mono small
      exact ⟨hlow.trans (le_mul_of_one_le_right (pow_nonneg hq.le n) hone'),
         (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hq.le h1.le)).trans hmx⟩
    obtain ⟨i,ipos,ile,opt⟩ := sorted_split L (by omega : 0<n)
    let j := 2*p+1-i
    have mass : 1 ≤ q^i+q^j := by
      rcases lt_or_eq_of_le ile with less|rfl
      · exact (by linarith [gap_pos hq h1 p] : 1≤1+gap p q).trans (mass_gap less hq h1 eq)
      · simpa [j,show 2*i+1-i=i+1 by omega] using eq.ge
    have jl : 0<j := by dsimp [j]; omega
    have dj : j≤n := by dsimp [j]; omega
    have D := distribute (q:=q) (f:=f) (h:=n) (i:=i) (j:=j) (by omega) dj
    have normEq : norm q f n = q^i*norm q f (n-i)+q^j*norm q f (n-j) := by
      rw [D]; unfold norm; rw [opt,Nat.cast_add]
    have K := centered_avg hp L hq (n-(p+1))
    rw [show n-(p+1)+p+1=n by omega] at K
    constructor
    · rw [normEq]
      have lo := add_le_add (mul_le_mul_of_nonneg_left (ih (n-i) (by omega)).1 (pow_nonneg hq.le i))
        (mul_le_mul_of_nonneg_left (ih (n-j) (by omega)).1 (pow_nonneg hq.le j))
      exact (show q^(2*p) ≤ q^i*q^(2*p)+q^j*q^(2*p) by
        nlinarith [mul_le_mul_of_nonneg_right mass (pow_nonneg hq.le (2*p))]).trans lo
    · have hi₁ := mul_le_mul_of_nonneg_left (ih (n-(p+1)+1) (by omega)).2 (pow_nonneg hq.le p)
      have hi₂ := mul_le_mul_of_nonneg_left (ih (n-(p+1)) (by omega)).2 (pow_nonneg hq.le (p+1))
      nlinarith [congrArg (· *(f (2*p):ℝ)) eq]

/-- Unconditional stabilization for every even alphabet, with a strictly positive spectral gap. -/
theorem eventual_central {p f} (hp : 0<p) (L : Law (2*p) f) :
    ∃ N, ∀ h ≥ N, Central p f h := by
  obtain ⟨q,hq,h1,eq⟩ := discount_exists p hp
  let m := q^(2*p)
  have hm : 0<m := pow_pos hq _
  have hg := gap_pos hq h1 p
  obtain ⟨l,hl,N,B⟩ := tail_band hp (pow_pos hq p) (pow_pos hq (p+1)) eq
    (centered_avg hp L hq) (norm_bounds hp L hq h1 eq)
    (show 0 < m*gap p q/2 by exact div_pos (mul_pos hm hg) (by norm_num))
  refine ⟨N+2*p+1,?_⟩
  intro h hh
  obtain ⟨i,hi,ile,opt⟩ := sorted_split L (by omega : 0<h)
  rcases lt_or_eq_of_le ile with less|rfl
  · exfalso
    let j := 2*p+1-i
    have dj : j≤h := by dsimp [j]; omega
    have D := distribute (q:=q) (f:=f) (h:=h) (i:=i) (j:=j) (by omega) dj
    have normEq : norm q f h = q^i*norm q f (h-i)+q^j*norm q f (h-j) := by
      rw [D]; unfold norm; rw [opt,Nat.cast_add]
    have ll : m≤l := hl
    have lo := add_le_add (mul_le_mul_of_nonneg_left (B (h-i) (by omega)).1 (pow_nonneg hq.le i))
      (mul_le_mul_of_nonneg_left (B (h-j) (by dsimp [j]; omega)).1 (pow_nonneg hq.le j))
    have ratio : 1+gap p q ≤ q^i+q^j := mass_gap less hq h1 eq
    have hi' := (B h (by omega)).2
    change norm q f h ≤ l+m*gap p q/2 at hi'
    nlinarith [mul_le_mul_of_nonneg_right ratio (hm.le.trans ll), mul_le_mul_of_nonneg_right ll hg.le,
      mul_pos hm hg]
  · simpa [Central,show 2*i+1-i=i+1 by omega] using opt

end FitchSupport
