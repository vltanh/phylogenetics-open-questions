module
public import BinaryPad.Defs
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

def extend (f : Frame k) (m : ℕ) (h : 0 < m) : Frame (k+1) where
  L := m * f.L
  a := Fin.cons m f.a
  v := Fin.cons f.L (fun i => m * f.v i)
  big := Nat.mul_pos h f.big
  prod := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [mul_left_comm (f.a j) m, f.prod]
  cross := by
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simp
    · rename_i i
      simp only [Fin.cons_succ,Fin.cons_zero]
      exact ⟨f.v i,(f.prod i).symm⟩
    · rename_i i j
      simp only [Fin.cons_succ]
      exact dvd_mul_of_dvd_right (f.cross _ _ (fun z => e (by rw [z]))) _

theorem total_extend (f : Frame k) (m : ℕ) (h : 0 < m) :
    (∑ i, (extend f m h).v i) = f.L + m*(∑ i, f.v i) := by
  rw [Fin.sum_univ_succ]
  simp [extend,mul_sum]

theorem short (n : ℕ) :
    ∃ f : Frame (n+1), n + 2 ≤ f.L ∧ (∀ i, 1 < f.a i) ∧ (∑ i, f.v i) + 1 = f.L := by
  induction n with
  | zero =>
    let f : Frame 1 := ⟨2,fun _ => 2,fun _ => 1,by decide,fun _ => rfl,
      fun _ _ _ => False.elim (by omega)⟩
    exact ⟨f,by simp [f]⟩
  | succ n ih =>
    obtain ⟨f,h,z,e⟩ := ih
    refine ⟨extend f (f.L+1) (by omega),?_,?_,?_⟩
    · change n+1+2 ≤ (f.L+1)*f.L
      nlinarith
    · intro i
      cases i using Fin.cases
      · simp [extend];omega
      · simp [extend,z]
    rw [total_extend]
    change _ = (f.L+1)*f.L
    nlinarith

theorem exists_tight (k : ℕ) (hk : 3 ≤ k) : ∃ f : Frame k, Tight f ∧ ∀ i, 1 < f.a i := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1+1 := ⟨k-2,by omega⟩
  obtain ⟨f,h,z,e⟩ := short n
  have big : 3 ≤ f.L := by omega
  refine ⟨extend f (f.L-1) (by omega),?_,?_⟩
  case refine_2 =>
    intro i
    cases i using Fin.cases
    · simp [extend];omega
    · simp [extend,z]
  rw [Tight,total_extend]
  change _ = (f.L-1)*f.L + 1
  nlinarith [show f.L-1+1=f.L by omega]

theorem positive (f : Frame k) (i : Fin k) : 0 < f.a i ∧ 0 < f.v i := by
  have h := f.big
  rw [← f.prod i] at h
  exact ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩

theorem one_slot (f : Frame k) (t : Tight f) (i : Fin k) :
    ∃ b : Fin k → ℕ, (∑ j, b j) = f.L - f.v i + 1 ∧
    (∀ j, f.L - f.v i ≤ f.a j * b j) ∧
    ∀ j, f.a i * b j = (f.a i-1) * f.v j + (if j = i then 1 else 0) := by
  have vi : f.v i ≤ f.L := by
    rw [← f.prod i]
    exact Nat.le_mul_of_pos_left _ (positive f i).1
  have d (j : Fin k) : f.a j ∣ (f.L - f.v i + (if j = i then 1 else 0)) := by
    split
    · rename_i e
      subst j
      have eq := add_sum_erase univ f.v (mem_univ i)
      unfold Tight at t
      rw [show f.L - f.v i + 1 = ∑ j ∈ univ.erase i, f.v j by omega]
      exact dvd_sum (fun j h => f.cross i j (mem_erase.mp h).1.symm)
    · rename_i e
      exact Nat.dvd_sub ⟨_,(f.prod j).symm⟩ (f.cross _ _ e)
  choose b hb using d
  have form (j : Fin k) :
      f.a i * b j = (f.a i-1) * f.v j + (if j = i then 1 else 0) := by
    apply Nat.eq_of_mul_eq_mul_left (positive f j).1
    have p := hb j
    have u := positive f i
    have e : f.a j * (if j = i then 1 else 0) = f.a i * (if j = i then 1 else 0) := by
      split
      · subst j; rfl
      · simp
    rw [mul_left_comm (f.a j),← p,mul_add (f.a j),mul_left_comm (f.a j),f.prod,e]
    rw [mul_add, Nat.mul_sub, f.prod, Nat.sub_mul,one_mul]
  refine ⟨b,?_,fun j => by rw [← hb j];omega,form⟩
  apply Nat.eq_of_mul_eq_mul_left (positive f i).1
  rw [mul_sum]
  simp only [form,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]
  unfold Tight at t
  rw [t,mul_add,mul_one,mul_add (f.a i),Nat.mul_sub, f.prod,mul_one, Nat.sub_mul, one_mul]
  have := (positive f i).1
  omega

end BinaryPad
