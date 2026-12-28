module

public import LinkedNetwork.Stability

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ} {l x u : Settings n b v} {α : Type} {K J : Op α} {d : ℝ}

lemma average_bound {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i ∈ range (m+1), |f i - g i| ≤ d) :
    |(∑ i ∈ range (m+1), coeff a i * f i) / (∑ i ∈ range (m+1), coeff a i) -
    (∑ i ∈ range (m+1), coeff a i * g i) / (∑ i ∈ range (m+1), coeff a i)| ≤ d := by
  have hp := start_positive ha m
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp, ← sum_sub_distrib,
    mul_comm d,Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (coeff_nonneg ha i)]
  exact mul_le_mul_of_nonneg_left (h i hi) (coeff_nonneg ha i)

lemma perturb_edge {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (hK : Law K) (hJ : Law J)
    (hd : 0 ≤ d) (q : ∀ F, unitPay F → ∀ s, |K F s - J F s| ≤ d)
    {F : α → ℝ} (hF : unitPay F) (m : ℕ) (s : α) :
    |truncated c K m F s - truncated a J m F s| ≤ c-a + m * d := by
  have e := (Proof.average (range (m+1)) (coeff a) (coeff c) (fun i => steps K i F s)
    (fun i _ => coeff_nonneg ha i) (fun i _ => coeff_mono ha h i) (start_positive ha m)
    (fun i _ => (hK.iter i).unit hF _)).trans (Proof.mean_cost ha h m)
  have g := average_bound ha m (fun i => steps K i F s) (fun i => steps J i F s)
    (d := m*d) (fun i hi => (power_bound hK hJ q hF i s).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)) hd))
  exact (abs_sub_le _ _ _).trans (add_le_add e g)

lemma drift_nonneg (e : enclosed l x u) : 0 ≤ drift l u :=
  sub_nonneg.mpr ((div_le_one (clock_pos u.dna)).mpr ((clock_order e).1.trans (clock_order e).2))

/-- `lem:phase` The variation allowance bounds each finite routing, transport or branch calculation. -/
theorem Proof.phase_bound {n b v : ℕ} {l x u : Settings n b v}
    (e : enclosed l x u) (m : ℕ) (a : Action n v) (F : State n → ℝ)
    (hF : unitPay F) (s : State n) :
    |Stage.approx m (phase x a) F s - Stage.approx m (phase l a) F s| ≤ variation l u m a := by
  cases a with
  | shift r t => simp [phase,Stage.approx,variation]
  | travel i p =>
    obtain ⟨h,g⟩ := mean_order e i p
    exact (perturb_edge (mean_nonneg l i p) h (jump_law _ _) (jump_law _ _) (drift_nonneg e)
      (fun _ h => jump_bound e _ h) hF m s).trans
      (add_le_add_left (sub_le_sub_right g _) _)
  | route i p q j =>
    have hr := e.2.2.2 i
    let A := F (board i p j s)
    let B := F (board i q j s)
    have h₁ : A ∈ Set.Icc (0:ℝ) 1 := hF _
    have h₂ : B ∈ Set.Icc (0:ℝ) 1 := hF _
    have z : |A-B| ≤ 1 := abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
    change |x.gamma i * A + (1-x.gamma i)*B - (l.gamma i * A + (1-l.gamma i)*B)| ≤ _
    rw [show x.gamma i * A + (1-x.gamma i)*B - (l.gamma i * A + (1-l.gamma i)*B) =
       (x.gamma i-l.gamma i)*(A-B) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hr.1) z).trans (sub_le_sub_right hr.2 _)

lemma stage_law (w : Settings n b v) (m : ℕ) (a : Action n v) :
    Law (Stage.approx m (phase w a)) := by
  cases a with
  | route i _ _ _ => exact coin_law (w.valid i) _ _
  | shift _ _ => exact move_law _
  | travel i p => exact truncated_law (mean_nonneg w i p) (jump_law _ _) m

lemma finite_bound (e : enclosed l x u) (m k : ℕ) (Y : Data n) (A : List (Action n v)) :
    let f := fun w : Settings n b v =>
      approxPlan m (A.map (phase w)) (steps (root w.dna) k (observed Y))
    unitPay (f x) ∧ ∀ s, |f x s - f l s| ≤ (A.map (variation l u m)).sum + k * drift l u := by
  induction A with
  | nil =>
    refine ⟨((root_law _).iter k).unit (observed_range _),?_⟩
    simp only [List.map_nil,List.sum_nil,zero_add]
    exact power_bound (root_law x.dna) (root_law l.dna)
      (fun _ h => jump_bound e _ h) (observed_range Y) k
  | cons a A ih =>
    obtain ⟨ht,h⟩ := ih
    have g := Proof.contract (stage_law l m a) ht h
    refine ⟨(stage_law x m a).unit ht, fun s => ?_⟩
    have t := Proof.phase_bound e m a _ ht s
    have r := (abs_sub_le _ _ _).trans (add_le_add t (g.2 s))
    simpa only [List.map_cons, List.sum_cons,approxPlan,List.foldr_cons,add_assoc] using r

lemma budget_le (e : enclosed l x u) (m : ℕ) (A : List (Action n v)) :
    budget m (A.map (phase x)) ≤ budget m (A.map (phase u)) := by
  induction A with
  | nil => exact le_rfl
  | cons a A ih =>
    simp only [budget,List.map_cons,List.sum_cons] at *
    apply add_le_add _ ih
    cases a with
    | route _ _ _ _ | shift _ _ => exact le_rfl
    | travel i p => exact coeff_mono (mean_nonneg x i p) (mean_order e i p).2 _

lemma residual_le (e : enclosed l x u) (k : ℕ) :
    residual x.dna k ≤ n * (1-l.dna.refresh / clock u.dna)^k := by
  have hl : l.dna.refresh ≤ x.dna.refresh := (e.2.1 (.inl ())).1
  have hz : l.dna.refresh / clock u.dna ≤ hazard x.dna :=
    (div_le_div_of_nonneg_left l.dna.positive.le (clock_pos _) (clock_order e).2).trans
      (div_le_div_of_nonneg_right hl (clock_pos _).le)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (survival_nonneg _) (sub_le_sub_left hz _) _) (by positivity)

/-- `thm:boxes` A corner score and computable allowance enclose every exact likelihood in the box. -/
theorem Proof.enclosure {n b v : ℕ} (N : Network n v) {l x u : Settings n b v}
    (e : enclosed l x u) (Y : Data n) (m k : ℕ) :
    |likelihood N x Y - score N l Y m k| ≤ allowance N l u m k := by
  have hs : |score N x Y m k - score N l Y m k| ≤ effect N l u m k :=
    (finite_bound e m k Y (schedule N)).2 _
  have ht := (Proof.certificate N x Y m k).2.1
  exact (abs_sub_le _ _ _).trans (add_le_add
    (ht.trans (add_le_add (budget_le e m _) (residual_le e k))) hs)

end
end LinkedNetwork
