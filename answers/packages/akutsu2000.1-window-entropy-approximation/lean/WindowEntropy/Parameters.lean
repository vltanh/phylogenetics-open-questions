module
public import WindowEntropy.Gap

/-! Prime periods and replication budgets for every positive soundness. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset

theorem primes_code (ι : Type) [Fintype ι] (δ : ℝ) (h : 0 < δ) :
    ∃ (P : ι → ℕ) (T : ℕ), GoodCode P T δ := by
  let H := ⌈2/δ⌉₊ + 1
  let P (i : ι) := Nat.nth Nat.Prime (H+(Fintype.equivFin ι i).val)
  let B := univ.sup P + 1
  have p : ∀ i, (P i).Prime := fun _ => Nat.prime_nth_prime _
  have q : ∀ i, 0 < P i := fun i => (p i).pos
  have u : 2/δ ≤ (H:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨P,H*B^2,Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) _),h.le,q,?_⟩
  intro i j ne
  have big : H ≤ P i := by
    have hh := Nat.add_two_le_nth_prime (H+(Fintype.equivFin ι i).val)
    unfold P
    omega
  have ub (x) : P x ≤ B := (le_sup (f:=P) (mem_univ x)).trans (Nat.le_succ _)
  refine ⟨(Nat.coprime_primes (p i) (p j)).mpr ?_,?_,?_⟩
  · intro e
    have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    exact ne ((Fintype.equivFin ι).injective (Fin.ext (Nat.add_left_cancel (hm.injective e))))
  · have l : (H:ℝ) ≤ (P i:ℝ)*P j := by
      exact_mod_cast big.trans (Nat.le_mul_of_pos_right _ (q j))
    have pos : (0:ℝ)<(P i:ℝ)*P j := by exact_mod_cast Nat.mul_pos (q i) (q j)
    rw [div_le_iff₀ pos]
    linarith [(div_le_iff₀ h).mp (u.trans l)]
  · have l : (P i:ℝ)*P j ≤ (B:ℝ)^2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul (ub i) (ub j)
    push_cast
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp u) (sq_nonneg (B:ℝ))]

variable {n m k d : ℕ}
theorem parameters (G : Game n m k d) (ε : ℝ) (pos : 0<ε) :
    ∃ (r : ℕ) (δ : ℝ), 0<r ∧ 0<δ ∧ Budget n m k d r δ ε := by
  obtain ⟨hn,hm,hk,hd⟩ := G.positive
  let r := ⌈(n:ℝ)/ε⌉₊ + 1
  have pr : 0<r := Nat.succ_pos _
  let A := (r:ℝ)*n
  let D := (m:ℝ)+(k*2*m:ℝ)^2
  have pa : 0 < A := by unfold A; positivity
  have pd : 0 < D := by unfold D; positivity
  have pq : 0 < scale m d r := by unfold scale; positivity
  let δ := ε*scale m d r/(A^2*D)
  have pp : 0<δ := by unfold δ; positivity
  have e : A^2 * (D*δ) = ε*scale m d r := by
    rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : A^2*D ≠ 0)]
  have bound (x : ℝ) (hx : x≤D) : A^2 * (x*δ) ≤ ε*scale m d r :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx pp.le) (sq_nonneg A)).trans e.le
  refine ⟨r,δ,pr,pp,bound _ (by unfold D; exact le_add_of_nonneg_right (sq_nonneg _)),
    bound _ (by unfold D; exact le_add_of_nonneg_left (by positivity)),?_⟩
  have nr : (n:ℝ)/ε ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have l : (r:ℝ) ≤ (r:ℝ)*d := by exact_mod_cast Nat.le_mul_of_pos_right r hd
  unfold scale
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp nr) (by positivity : (0:ℝ)≤r*m),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (by positivity : 0 ≤ ε*m)]

theorem binary_reduction (G : Game n m k d) (ε : ℝ) (pos : 0<ε) :
    ∃ (I : Input) (Z : ℝ), I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ 0<Z ∧
      (Perfect G → ∃ u, legal I u ∧ (1-ε)*Z ≤ weight I * information I u) ∧
      (Sparse G ε → ∀ u, legal I u → weight I * information I u ≤ 6*ε*Z) := by
  obtain ⟨r,δ,hr,hδ,b⟩ := parameters G ε pos
  obtain ⟨P,T,good⟩ := primes_code (Key n m k r) δ hδ
  refine ⟨encode G P T hr good.1,T*scale m d r,rfl,fun _ => rfl,?_,?_⟩
  · have ht := good.1
    obtain ⟨_,hm,_,hd⟩ := G.positive
    unfold scale
    positivity
  · simpa only [mul_assoc] using entropy_gap G hr good b
end WindowEntropy
