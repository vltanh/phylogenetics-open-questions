module
public import BackboneDegree.Reduce
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

theorem absorb (b : ℕ) (hb : 0 < b) : ∃ c : ℕ, ∀ r : ℕ, 2 ≤ r →
    b^r ≤ c * r^(r-2) := by
  refine ⟨b^b + b^2,fun r hr => ?_⟩
  rcases le_total b r with h|h
  · calc
      b^r = b^2 * b^(r-2) := by rw [← pow_add, Nat.add_sub_of_le hr]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_left h _)
  exact (Nat.pow_le_pow_right hb h).trans
    ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))

theorem local_work_bound : ∃ c : Nat, ∀ d : Nat, tableWork d ≤ c * 3 ^ d := by
  have aux (d : ℕ) : d^4 * 2^d ≤ 12^4 * 3^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      by_cases h : d < 12
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left h 4) (Nat.pow_le_pow_left (by decide) _)
      have h1 : 2*(d+1)^4 ≤ 3*d^4 := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        rw [hx]
        ring_nf
        omega
      calc
        _ = 2*(d+1)^4 * 2^d := by ring
        _ ≤ 3*d^4 * 2^d := Nat.mul_le_mul_right _ h1
        _ = 3 * (d^4 * 2^d) := by ring
        _ ≤ 3 * (12^4 * 3^d) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  refine ⟨12^4+1,fun d => ?_⟩
  rw [tableWork,add_mul,one_mul]
  exact Nat.add_le_add_right (aux d) _

theorem degree_alphabet_bound : ∃ c : Nat, ∀ r n k : Nat, 2 ≤ r → 1 ≤ n → 1 ≤ k →
    ∀ ds : List Nat, ds.length ≤ n → (∀ d ∈ ds, d ≤ r) →
      n ^ 2 * k + (ds.map (fun d => 3 ^ d)).sum ≤ c * (r ^ (r - 2)) * n ^ 2 * k := by
  obtain ⟨c,h⟩ := absorb 3 (by decide)
  refine ⟨c+1,fun r n k hr _hn hk ds hl hd => ?_⟩
  have hu : (ds.map (fun d => 3 ^ d)).sum ≤ n * 3^r := by
    have h' := List.sum_le_length_nsmul (ds.map (fun d => 3^d)) (3^r) (by
      intro v hv
      obtain ⟨d,hh,rfl⟩ := List.mem_map.mp hv
      exact Nat.pow_le_pow_right (by decide) (hd _ hh))
    simp only [List.length_map,nsmul_eq_mul,Nat.cast_id] at h'
    exact h'.trans (Nat.mul_le_mul_right _ hl)
  have hm : n ≤ n^2 * k := (Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_right _ hk)
  calc
    _ ≤ r^(r-2) * (n^2*k) + n * 3^r := Nat.add_le_add
      (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)) hu
    _ ≤ r^(r-2) * (n^2*k) + n^2*k * (c*r^(r-2)) :=
      Nat.add_le_add_left (Nat.mul_le_mul hm (h r hr)) _
    _ = _ := by ring

theorem linear_size (_hr : 2 ≤ r) (hn : 1 ≤ n) : limit r n ≤ 5 * 4^r * n := by
  have ha : cap r ≤ 4^r := (min_le_left _ _).trans (Nat.pow_le_pow_left (by decide) _)
  have hb : r * cap r ≤ 4^r := by
    calc
      _ ≤ 2^r * 2^r := Nat.mul_le_mul Nat.lt_two_pow_self.le (min_le_left _ _)
      _ = _ := by rw [← mul_pow]; rfl
  have hp : potential r n ≤ 2*n := by unfold potential; omega
  have he : 1 + r*cap r ≤ 2*4^r := by
    have := Nat.one_le_pow r 4 (by decide)
    omega
  calc
    _ ≤ 4^r * n + (2*4^r)*(2*n) := Nat.add_le_add
      (ha.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul he hp)
    _ = _ := by ring

theorem polynomial_time {r n k j : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hk : j ≤ k)
    (hj : j ≤ limit r n) :
    4^r * n^2 * k + 4^r * n * j^2 ≤ 6 * r^5 * 4^r * n^2 * k := by
  have a : cap r ≤ r^4 := min_le_right _ _
  have b : cap r ≤ r^5 := a.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h : 1 ≤ r^5 := Nat.one_le_pow 5 r (by omega)
  have p : potential r n ≤ 2*n := by unfold potential; omega
  have c : j ≤ 5*r^5*n := by
    have e : 1 + r*cap r ≤ 2*r^5 := by
      have : r*cap r ≤ r^5 := (Nat.mul_le_mul_left r a).trans_eq (pow_succ' r 4).symm
      omega
    calc
      j ≤ r^5*n + 2*r^5*(2*n) := hj.trans (Nat.add_le_add
        (b.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul e p))
      _ = _ := by ring
  have hj' : j^2 ≤ (5*r^5*n)*k := by rw [sq]; exact Nat.mul_le_mul c hk
  calc
    _ ≤ r^5 * (4^r * n^2 * k) + 4^r * n * (5*r^5*n*k) :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ h) (Nat.mul_le_mul_left _ hj')
    _ = _ := by ring

theorem uniform_time : ∃ c : ℕ, ∀ r n k j : ℕ, 2 ≤ r → 1 ≤ n → j ≤ k → j ≤ limit r n →
    4^r * n^2 * k + 4^r * n * j^2 ≤ c * r^(r-2) * n^2 * k := by
  obtain ⟨c,h⟩ := absorb 16 (by decide)
  refine ⟨6*c,fun r n k j hr hn hk hj => ?_⟩
  have h1 : 4^r ≤ 16^r := Nat.pow_le_pow_left (by decide) _
  have h2 : j^2 ≤ (5 * 4^r * n) * k := by
    rw [sq]
    exact Nat.mul_le_mul (hj.trans (linear_size hr hn)) hk
  calc
    _ ≤ 16^r * n^2 * k + 4^r*n * (5 * 4^r * n * k) := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)) (Nat.mul_le_mul_left _ h2)
    _ = 6 * 16^r * n^2 * k := by
      rw [show (16:ℕ)^r = 4^r * 4^r by rw [← mul_pow]; rfl]
      ring
    _ ≤ 6 * (c * r^(r-2)) * n^2 * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (h r hr)))
    _ = _ := by ring

end BackboneDegree
