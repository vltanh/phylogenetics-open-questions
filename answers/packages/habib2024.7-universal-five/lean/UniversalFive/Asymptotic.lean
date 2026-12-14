module
public import UniversalFive.Growth
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

theorem harmonic (R K b : ℕ) (pos : 0 < R) :
    b*K ≤ 2 * ∑ t ∈ Ico R (R*2^b), (K/t + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    let U := R*2^b
    have hu : 0 < U := by unfold U; positivity
    have le : R ≤ U := Nat.le_mul_of_pos_right _ (by positivity)
    have z : K ≤ 2 * ∑ t ∈ Ico U (U*2), (K/t+1) := by
      calc
        K ≤ U*2*(K/(U*2)+1) := (Nat.lt_mul_div_succ K (by omega)).le
        _ = 2 * ∑ _t ∈ Ico U (U*2), (K/(U*2)+1) := by
          rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Ico,show U*2-U=U by omega]; ring
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          apply sum_le_sum
          intro t ht
          obtain ⟨i,j⟩ := mem_Ico.mp ht
          exact Nat.add_le_add_right (Nat.div_le_div_left j.le (hu.trans_le i)) _
    rw [pow_succ,← mul_assoc,← sum_Ico_consecutive _ le (by omega),mul_add,Nat.succ_mul]
    exact Nat.add_le_add ih z

theorem scale_cost {m t K : ℕ} (ht : 2*m+5 ≤ t) (hk : t ≤ K) :
    ((1+2*(2^m*2^t))*(2*2^m+4))^(K/t+1) ≤ 2^(4*K) := by
  have hi : 1 ≤ (2:ℕ)^m := by change 0 < _; positivity
  have hj : 1 ≤ (2:ℕ)^m*2^t := by change 0 < _; positivity
  have a : 1+2*(2^m*2^t) ≤ 4*(2^m*2^t) := by omega
  have b : 2*2^m+4 ≤ 8*2^m := by omega
  have v : 4*(2^m*2^t)*(8*2^m) = 2^(t+(2*m+5)) := by
    rw [pow_add,pow_add,mul_comm 2 m,pow_mul]
    ring
  calc
    _ ≤ (4*(2^m*2^t)*(8*2^m))^(K/t+1) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul a b) _
    _ ≤ _ := by
      rw [v,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have w := Nat.mul_le_mul_right (K/t+1) ht
      rw [add_mul]
      nlinarith [Nat.mul_div_le K t]

theorem scaled {n k m R b c : ℕ} (h : hasHost k n) (hn : n ≤ 2^((2:ℕ)^m))
    (hr : 2*m+5 ≤ R) (large : 2*2^c < b) (eq : 2^m = R*2^b*2^c) :
    k ≤ 2^(5*(R*2^b)) := by
  let K := R*2^b
  have r : 0 < R := by omega
  have p : 0 < K := by unfold K; positivity
  have hc : 2^m < ∑ t ∈ Ico R K, (K/t + 1) := by
    have g : b*K ≤ 2 * ∑ t ∈ Ico R K, (K/t + 1) := harmonic R K b r
    have y : 2^m = K*2^c := eq
    nlinarith [Nat.mul_lt_mul_of_pos_right large p]
  have hb := scale_bound h hn (Ico R K)
    (fun t ht => r.trans_le (mem_Ico.mp ht).1) (fun t => K/t) hc
  refine hb.trans ?_
  have v : 1 + K ≤ 2^K := by rw [add_comm]; exact Nat.lt_two_pow_self
  have e : 1 ≤ (2:ℕ)^(4*K) := by change 0 < _; positivity
  calc
    _ ≤ 1 + ∑ _t ∈ Ico R K, 2^(4*K) := by
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro t h
      exact scale_cost (hr.trans (mem_Ico.mp h).1) (mem_Ico.mp h).2.le
    _ ≤ (1+K)*2^(4*K) := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Ico,add_mul,one_mul]
      exact Nat.add_le_add e (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ ≤ 2^K*2^(4*K) := Nat.mul_le_mul_right _ v
    _ = _ := by rw [← pow_add]; congr 1; unfold K; ring

theorem fast_doubling {q : ℕ} (h : 6 ≤ q) : 8*q+13 ≤ 2^q := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega


/-- An explicit lower bound in terms of the order of the host. -/
theorem power_bound {k n : ℕ} (h : hasHost k n)
    (large : 28 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    k^(Nat.clog 2 (Nat.clog 2 n)) < n^80 := by
  let m := Nat.clog 2 (Nat.clog 2 n)
  change 28 ≤ m at large
  have bound : n ≤ 2^((2:ℕ)^m) :=
    (Nat.le_pow_clog (by decide : 1<2) n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide : 1<2) _))
  have lo : 2^((2:ℕ)^(m-1)) < n := by
    by_contra! le
    have f := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr le
    have z : m ≤ m-1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr f
    omega
  let c := Nat.log 2 (m/4)
  have cm : c ≤ m/4 := Nat.log_le_self _ _
  have cp : 2^c ≤ m/4 := Nat.pow_log_le_self _ (by omega)
  have mc : m ≤ 8*2^c := by
    have u : m/4 < 2^(c+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at u
    omega
  let b := 2*2^c+1
  let q := m-c-b
  have e : m = q+b+c := by unfold q b; omega
  have s : 2*m+5 ≤ 2^q := by
    have g : 2*m+5 ≤ 8*q+13 := by unfold b at e; omega
    exact g.trans (fast_doubling (by unfold b at e; omega))
  have p : (2:ℕ)^m = 2^q*2^b*2^c := by rw [← pow_add,← pow_add,← e]
  have j := scaled h bound s (by unfold b; omega : 2*2^c < b) p
  apply lt_of_le_of_lt (Nat.pow_le_pow_left j m)
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left lo (by decide : 80 ≠ 0))
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have u : 2^m = 2^(m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have z := Nat.mul_le_mul_left (2^q*2^b) mc
  nlinarith

/-- Every fixed power of the agreement size is eventually smaller than the host order. -/
theorem superpolynomial (a : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, hasHost k n → k^a < n := by
  let M := 80*a+28
  refine ⟨2^((2:ℕ)^M)+1,?_⟩
  intro k hk n h
  let m := Nat.clog 2 (Nat.clog 2 n)
  have high : M < m := by
    by_contra! bad
    have bound : n ≤ 2^((2:ℕ)^m) :=
      (Nat.le_pow_clog (by decide : 1<2) n).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide : 1<2) _))
    have t := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
    have w := hk.trans (h.1.trans (bound.trans t))
    omega
  have w : k^m < n^80 := power_bound h (by change 28 ≤ m; unfold M at high; omega)
  by_contra! le
  have g := Nat.pow_le_pow_left le 80
  rw [← pow_mul,mul_comm a] at g
  exact (not_le.mpr w) (g.trans (Nat.pow_le_pow_right ((Nat.succ_pos _).trans_le hk) (by unfold M at high; omega)))

end UniversalFive
