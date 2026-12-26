module
public import BinaryPad.Tape
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

theorem tight_bound (f : Frame k) (t : Tight f) (r : ℕ) (x : Fin k → ℕ)
    (h : ∀ i, r ≤ f.a i*x i) (u : ∀ i, 0 < x i) : r+1 ≤ ∑ i, x i := by
  have p : 0 < k := by
    by_contra! c
    obtain rfl : k = 0 := by omega
    simp [Tight] at t
  by_cases z : r = 0
  · have g := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ ⟨0,p⟩)
    have := u ⟨0,p⟩
    omega
  have le (i : Fin k) : r * f.v i ≤ f.L*x i := by
    rw [← f.prod i, mul_right_comm]
    simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (f.v i) (h i)
  have l := sum_le_sum (s := univ) (fun i _ => le i)
  simp only [← mul_sum] at l
  unfold Tight at t
  rw [t] at l
  by_contra! e
  have c := Nat.mul_le_mul_left f.L (show (∑ i, x i) ≤ r by omega)
  nlinarith [show 0 < r by omega]

theorem tape_upper (f : Frame k) (t : Tight f) (w : Word) (x : Fin k → ℕ)
    (h : ∀ i, w.Sublist (tape (f.a i) (x i))) : w.length ≤ ∑ i, x i := by
  have p : 0 < k := by
    by_contra! c
    obtain rfl : k = 0 := by omega
    simp [Tight] at t
  rcases binary_cases (h ⟨0,p⟩) with ⟨r,rfl⟩ | ⟨r,s,rfl⟩
  · rw [List.length_replicate]
    by_cases z : r = 0
    · omega
    have b (i : Fin k) : r ≤ f.a i*x i := by
      simpa [List.replicate_sublist_iff,tape_zeros] using h i
    have g (i : Fin k) : 0 < x i := by
      have l := b i
      by_contra! l'
      rw [show x i = 0 by omega,mul_zero] at l
      omega
    exact le_of_lt (tight_bound f t r x b g)
  choose b c m using fun j => budget_run (h j)
  have b' := tight_bound f t r b (fun i => (m i).2.2.1) (fun i => (m i).2.1)
  have c' := tape_upper f t s c (fun i => (m i).2.2.2)
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => (m i).1)
  rw [eq,sum_add_distrib]
  simp [run]
  omega
termination_by w.length
decreasing_by simp_all [run]; omega

theorem room_add (f : Frame k) (x y : Fin k → ℕ) (p : Room f x) (q : Room f y) :
    Room f (fun i => x i + y i) := by
  obtain ⟨u,e,a⟩ := p
  obtain ⟨v,g,b⟩ := q
  refine ⟨u ++ v,by simp [e,g,sum_add_distrib],fun i => ?_⟩
  rw [tape_add]
  exact (a i).append (b i)

theorem room_scale (f : Frame k) (x : Fin k → ℕ) (p : Room f x) (n : ℕ) :
    Room f (fun i => n*x i) := by
  induction n with
  | zero => exact ⟨[],by simp,fun _ => List.nil_sublist _⟩
  | succ n ih => simpa only [Nat.succ_mul] using room_add f _ _ ih p

theorem base_room (f : Frame k) (t : Tight f) : Room f f.v := by
  refine ⟨run f.L,by simp [run,Tight] at *;exact t.symm,fun i => ?_⟩
  exact run_fits _ _ _ (f.prod i).symm.le (positive f i).2

theorem extra_room (f : Frame k) (t : Tight f) (i : Fin k) (h : 1 < f.a i) :
    Room f (fun j => (f.a i-1)*f.v j + if j=i then 1 else 0) := by
  obtain ⟨b,s,l,p⟩ := one_slot f t i
  have u : 0 < f.L - f.v i := by
    have := (positive f i).2
    rw [← f.prod i]
    exact Nat.sub_pos_of_lt (by nlinarith)
  have g : Room f b := by
    refine ⟨run (f.L-f.v i),by simp [run,s],fun j => ?_⟩
    apply run_fits _ _ _ (l j)
    exact Nat.pos_of_mul_pos_left (u.trans_le (l j))
  simpa only [p] using room_scale f _ g (f.a i)

theorem allocation (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (T : ℕ) (x : Fin k → ℕ) (h : (∑ i, (f.a i-1)*x i) ≤ T) :
    Room f (fun j => T*f.v j + x j) := by
  have add (s : Finset (Fin k)) :
      Room f (fun j => (∑ i ∈ s, (f.a i-1)*x i)*f.v j + (if j ∈ s then x j else 0)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp,fun _ => List.nil_sublist _⟩
    | @insert a s ha ih =>
      have p := room_scale f _ (extra_room f t a (ok a)) (x a)
      have q := room_add f _ _ p ih
      convert q using 1
      funext j
      rw [sum_insert ha]
      by_cases e : j = a
      · subst j;simp [ha];ring
      simp [e]
      ring
  have p := room_scale f _ (base_room f t) (T - ∑ i, (f.a i-1)*x i)
  have q := room_add f _ _ p (add univ)
  convert q using 1
  funext j
  simp only [mem_univ,ite_true,← add_assoc,← add_mul,Nat.sub_add_cancel h]

end BinaryPad
