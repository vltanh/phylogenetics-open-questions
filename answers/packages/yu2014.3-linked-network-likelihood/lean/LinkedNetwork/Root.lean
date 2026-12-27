module

public import LinkedNetwork.Absorb

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {n b : ℕ} {S : State n}

lemma root_scale (D : Scheme n b) (c : ℝ) (F : State n → ℝ) (S : State n) :
    root D (fun x => c * F x) S = c * root D F S := by
  simp only [root, jump, draw, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc']

lemma live_decay (D : Scheme n b) (k : ℕ) (i : Fin n) (S : State n) :
    steps (root D) k (liveBit i) S ≤ (1-hazard D)^k * liveBit i S := by
  induction k generalizing S with
  | zero => simp [steps]
  | succ k ih =>
    have h := (root_law D).mono (G := fun x => (1-hazard D)^k * liveBit i x) ih S
    rw [root_scale] at h
    rw [pow_succ, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (Proof.survival D i S)
      (pow_nonneg (survival_nonneg D) _))

lemma pending_sum (S : State n) : pending S ≤ ∑ i, liveBit i S := by
  have ht : ∀ i ∈ univ, 0 ≤ liveBit i S := fun i _ => (live_range i S).1
  unfold pending
  split
  · rename_i he
    obtain ⟨i, hi⟩ := he
    have b := single_le_sum ht (mem_univ i)
    simpa only [liveBit, hi, ite_true] using b
  · exact sum_nonneg ht

/-- `thm:absorption` The probability of any unresolved observation decays geometrically from every input. -/
theorem Proof.absorption {n b : ℕ} (D : Scheme n b) (k : ℕ) (S : State n) :
    steps (root D) k pending S ≤ residual D k ∧
    Filter.Tendsto (residual D) Filter.atTop (nhds 0) := by
  constructor
  · have hk := (root_law D).iter k
    have a := hk.mono (G := fun x => ∑ i, liveBit i x) pending_sum S
    rw [hk.sum univ liveBit] at a
    have h : ∀ i, steps (root D) k (liveBit i) S ≤ (1-hazard D)^k := fun i =>
      (live_decay D k i S).trans (mul_le_of_le_one_right
        (pow_nonneg (survival_nonneg D) _) (live_range i S).2)
    apply a.trans
    simpa [residual] using sum_le_sum (s := univ) (fun i _ => h i)
  · have e := tendsto_pow_atTop_nhds_zero_of_lt_one (survival_nonneg D)
      (sub_lt_self _ (hazard_pos D))
    unfold residual
    simpa using e.const_mul (n:ℝ)

lemma observed_range (Y : Data n) : unitPay (observed Y) := by
  intro S
  unfold observed
  split <;> simp

lemma lower_range (Y : Data n) : unitPay (lower Y) := by
  intro S
  unfold lower
  split
  · simp
  · exact observed_range Y S

lemma lower_obs (Y : Data n) (S : State n) :
    lower Y S ≤ observed Y S ∧ observed Y S ≤ lower Y S + pending S := by
  unfold lower pending
  split
  · rw [zero_add]
    exact observed_range Y S
  · simp

lemma done_event (D : Scheme n b) (h : ¬unfinished S) (e : Event n b) :
    let R := event D (fun _ => True) e S
    ¬unfinished R ∧ R.bases = S.bases := by
  have z : ∀ i, S.live i = false := by
    intro i
    exact Bool.eq_false_iff.mpr fun a => h ⟨i,a⟩
  have a := fun i => Proof.final_base D S (fun _ => True) e i (z i)
  exact ⟨fun ⟨i,hi⟩ => Bool.false_ne_true ((a i).1.symm.trans hi), funext fun i => (a i).2⟩

lemma root_done (D : Scheme n b) (Y : Data n) (h : ¬unfinished S) :
    root D (lower Y) S = lower Y S ∧ root D pending S = pending S := by
  have z := fun e => done_event D h e
  have h₁ : ∀ e, lower Y (event D (fun _ => True) e S) = lower Y S := fun e => by
    simp only [lower, (z e).1, h, ite_false, observed, (z e).2]
  have h₂ : ∀ e, pending (event D (fun _ => True) e S) = pending S := fun e => by
    simp only [pending, (z e).1, h, ite_false]
  have hr := (root_law D).const
  constructor
  · simpa only [root, jump, draw, h₁] using hr (lower Y S) S
  · simpa only [root, jump, draw, h₂] using hr (pending S) S

lemma root_monotone (D : Scheme n b) (Y : Data n) (S : State n) :
    Monotone (fun k => steps (root D) k (lower Y) S) := by
  have h : ∀ x, lower Y x ≤ root D (lower Y) x := by
    intro x
    by_cases hx : unfinished x
    · have a := ((root_law D).unit (lower_range Y) x).1
      simpa only [lower, hx, ite_true] using a
    · exact (root_done D Y hx).1.ge
  apply monotone_nat_of_le_succ
  intro k
  rw [step_add]
  exact ((root_law D).iter k).mono h S

lemma lower_upper (D : Scheme n b) (Y : Data n) (k : ℕ) (S : State n) :
    steps (root D) k (lower Y) S ≤ lower Y S + pending S := by
  by_cases h : unfinished S
  · have a := (((root_law D).iter k).unit (lower_range Y) S).2
    simpa only [lower, pending, h, ite_true, zero_add] using a
  · have g : steps (root D) k (lower Y) S = lower Y S := by
      induction k generalizing S with
      | zero => rfl
      | succ k ih =>
        have he := fun e => ih _ (done_event D h e).1
        simp only [steps, root, jump, draw] at he ⊢
        simp only [he]
        exact (root_done D Y h).1
    simp [g, pending,h]

lemma bracket (D : Scheme n b) (Y : Data n) (k : ℕ) (S : State n) :
    steps (root D) k (lower Y) S ≤ infinity D Y S ∧
    infinity D Y S ≤ steps (root D) k (lower Y) S + steps (root D) k pending S := by
  have hk := (root_law D).iter k
  have h : ∀ m, steps (root D) m (lower Y) S ≤
      steps (root D) k (lower Y) S + steps (root D) k pending S := by
    intro m
    have e := hk.mono (G := fun x => lower Y x + pending x) (lower_upper D Y m) S
    rw [hk.add, ← step_add] at e
    exact (root_monotone D Y S (Nat.le_add_left m k)).trans e
  have u : ∀ y ∈ Set.range (fun m => steps (root D) m (lower Y) S),
      y ≤ steps (root D) k (lower Y) S + steps (root D) k pending S :=
    Set.forall_mem_range.mpr h
  exact ⟨le_csSup ⟨_,u⟩ ⟨k,rfl⟩, csSup_le (Set.range_nonempty _) u⟩

/-- `thm:root` The ancestral likelihood is a unit payoff certified by finite default-filled evaluation. -/
theorem Proof.ancestral {n b : ℕ} (D : Scheme n b) (Y : Data n) (k : ℕ) :
    unitPay (infinity D Y) ∧ ∀ S,
      |infinity D Y S - steps (root D) k (observed Y) S| ≤ residual D k := by
  constructor
  · intro S
    refine ⟨((lower_range Y S).1.trans (bracket D Y 0 S).1), ?_⟩
    exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun m =>
      (((root_law D).iter m).unit (lower_range Y) S).2)
  · intro S
    have hk := (root_law D).iter k
    have a := hk.mono (F := lower Y) (G := observed Y) (fun x => (lower_obs Y x).1) S
    have c := hk.mono (F := observed Y) (G := fun x => lower Y x + pending x)
      (fun x => (lower_obs Y x).2) S
    rw [hk.add] at c
    obtain ⟨lo,hi⟩ := bracket D Y k S
    have u := (Proof.absorption D k S).1
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end LinkedNetwork
