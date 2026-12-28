import Collinear.StatisticalRisk

-- BEGIN SATURATION DEFINITIONS
namespace Collinear.JC
noncomputable section
open scoped Classical

abbrev RefColumn := DNA × DNA × DNA
def refProb (c : RefColumn) : ℚ≥0 := referenceMass c.1 c.2.1 c.2.2
def colPosterior (leaf branch : Bool) (c : RefColumn) (a : DNA) : ℚ≥0 :=
  if branch then posterior leaf c.2.1 c.1 c.2.2 a
  else posterior leaf c.1 c.2.1 c.2.2 a
def unanimous (a : DNA) : RefColumn := (a,a,a)
def unanimousBlock (k : ℕ) (w : Fin k → DNA) : Fin k → RefColumn :=
  fun t => unanimous (w t)

def eventMass {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) : ℚ≥0 :=
  ∑ x : Ω, if E x then p x else 0
def iid {Ω : Type*} (p : Ω → ℚ≥0) (N : ℕ) (sample : Fin N → Ω) : ℚ≥0 :=
  ∏ i : Fin N, p (sample i)
def covered {Ω T : Type*} (target : T → Ω) {N : ℕ} (sample : Fin N → Ω) : Prop :=
  ∀ w, ∃ i, sample i = target w

def flatColumn (k N : ℕ) (A : Fin N → Fin k → RefColumn) (j : ℕ) : RefColumn :=
  if hj : j / k < N then
    if ht : j % k < k then A ⟨j/k,hj⟩ ⟨j%k,ht⟩ else unanimous 0
  else unanimous 0
def fullDatabase (branch : Bool) (n k : ℕ) (A : ℕ → RefColumn) (w : Fin k → DNA) : ℚ≥0 :=
  Finset.univ.sup fun leaf : Bool =>
    (Finset.range (n+1-k)).sup fun j =>
      ∏ t : Fin k, colPosterior leaf branch (A (j+t.val)) (w t)
def saturated (k N : ℕ) (A : Fin N → Fin k → RefColumn) : Prop :=
  ∀ branch w, fullDatabase branch (N*k) k (flatColumn k N A) w = (85/106 : ℚ≥0)^k
def failureBound (k N : ℕ) : ℚ≥0 :=
  ((4 : ℕ) : ℚ≥0)^k * (1 - (((53 : ℕ) : ℚ≥0) / ((2048 : ℕ) : ℚ≥0))^k)^N

def conditionalRead (branch : Bool) (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (q : Fin N → Fin k → DNA) : ℚ≥0 :=
  ∏ b : Fin N, ∏ t : Fin k, colPosterior true branch (A b t) (q b t)
def jointRead (branch : Bool) (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : ℚ≥0 :=
  iid (iid refProb k) N z.1 * conditionalRead branch k N z.1 z.2

def siteP (c : RefColumn) (a : DNA) : ℚ≥0 := refProb c * colPosterior true false c a
def siteQ (c : RefColumn) (a : DNA) : ℚ≥0 := refProb c * colPosterior true true c a
def siteEnvelope (c : RefColumn) (a : DNA) : ℚ≥0 :=
  if c = (0,1,0) ∨ c = (1,0,0) then refProb c * budget a
  else (siteP c a + siteQ c a) / 2
def sampleEnvelope (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : ℚ≥0 :=
  ∏ b : Fin N, ∏ t : Fin k, siteEnvelope (z.1 b t) (z.2 b t)

end
end Collinear.JC
-- END SATURATION DEFINITIONS

namespace Collinear.JC
noncomputable section
open scoped Classical

theorem iid_total {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (N : ℕ) :
    (∑ sample : Fin N → Ω, iid p N sample) = (∑ x : Ω, p x)^N := by
  exact (Fintype.sum_pow p N).symm

theorem event_complement {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) :
    eventMass p E + eventMass p (fun x => ¬ E x) = ∑ x : Ω, p x := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [h]

theorem event_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E F : Ω → Prop)
    (h : ∀ x, E x → F x) : eventMass p E ≤ eventMass p F := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases he : E x
  · simp [he, h x he]
  · simp [he]

theorem event_union_bound {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : Ω → ℚ≥0) (E : T → Ω → Prop) :
    eventMass p (fun x => ∃ t, E t x) ≤ ∑ t : T, eventMass p (E t) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : ∃ t, E t x
  · obtain ⟨t,ht⟩ := he
    have hex : ∃ t, E t x := ⟨t,ht⟩
    have hterm : (if E t x then p x else 0) ≤ ∑ t : T, if E t x then p x else 0 :=
      Finset.single_le_sum (f := fun t => if E t x then p x else 0)
        (fun _ _ => zero_le) (Finset.mem_univ t)
    simpa [hex,ht] using hterm
  · simp [he]

theorem iid_restrict {Ω : Type*} (p : Ω → ℚ≥0) (E : Ω → Prop)
    (N : ℕ) (sample : Fin N → Ω) :
    iid (fun x => if E x then p x else 0) N sample =
      if ∀ i, E (sample i) then iid p N sample else 0 := by
  classical
  by_cases h : ∀ i, E (sample i)
  · simp [iid,h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem iid_event_all {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) (N : ℕ) :
    eventMass (iid p N) (fun sample => ∀ i, E (sample i)) = (eventMass p E)^N := by
  classical
  unfold eventMass
  rw [← iid_total]
  apply Finset.sum_congr rfl
  intro sample _
  rw [iid_restrict]
  split_ifs <;> rfl

theorem iid_misses {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (t : Ω) (N : ℕ) :
    eventMass (iid p N) (fun sample => ∀ i, sample i ≠ t) = (1-p t)^N := by
  classical
  rw [iid_event_all p (fun x => x ≠ t) N]
  have hs : eventMass p (fun x => x ≠ t) + p t = 1 := by
    simpa [eventMass,hp] using event_complement p (fun x => x ≠ t)
  rw [eq_tsub_of_add_eq hs]

theorem coupon_failure {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω]
    (p : Ω → ℚ≥0) (hp : (∑ x : Ω, p x) = 1)
    (target : T → Ω) (a : ℚ≥0) (ha : ∀ w, p (target w) = a) (N : ℕ) :
    eventMass (iid p N) (fun sample => ¬ covered target sample) ≤
      Fintype.card T * (1-a)^N := by
  classical
  have hu := event_union_bound (iid p N) (fun w sample => ∀ i, sample i ≠ target w)
  simp only [covered,not_forall,not_exists] at *
  calc
    _ ≤ ∑ w : T, eventMass (iid p N) (fun sample => ∀ i, sample i ≠ target w) := hu
    _ = _ := by simp_rw [iid_misses p hp,ha]; simp

theorem ref_prob_total : (∑ c : RefColumn, refProb c) = 1 := by
  simpa [refProb,Fintype.sum_prod_type] using reference_mass_stochastic

theorem ref_prob_unanimous (a : DNA) : refProb (unanimous a) = 53/2048 := by
  fin_cases a <;> norm_num [refProb,unanimous,referenceMass,doubleKernel,Fin.sum_univ_succ]

set_option maxHeartbeats 16000000 in
theorem posterior_cap (leaf : Bool) (a b c x : DNA) : posterior leaf a b c x ≤ 85/106 := by
  cases leaf <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;>
    norm_num [posterior,leafMass,midpointMass,referenceMass,kernel,doubleKernel,Fin.sum_univ_succ] <;> decide +kernel

theorem posterior_unanimous (a : DNA) : posterior false a a a a = 85/106 := by
  fin_cases a <;>
    norm_num [posterior,midpointMass,referenceMass,kernel,doubleKernel,Fin.sum_univ_succ]

theorem col_posterior_total (leaf branch : Bool) (c : RefColumn) :
    (∑ a : DNA, colPosterior leaf branch c a) = 1 := by
  cases branch <;> simpa [colPosterior] using posterior_stochastic leaf _ _ _

theorem flat_column_at (k N : ℕ) (hk : 0 < k) (A : Fin N → Fin k → RefColumn)
    (b : Fin N) (t : Fin k) : flatColumn k N A (b.val*k+t.val) = A b t := by
  have hd : (b.val*k+t.val)/k = b.val := by
    rw [Nat.mul_comm b.val k,Nat.add_comm,Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt t.isLt,zero_add]
  have hm : (b.val*k+t.val)%k = t.val := by
    rw [Nat.mul_comm b.val k,Nat.add_comm,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt t.isLt]
  simp [flatColumn,hd,hm,b.isLt,t.isLt]

theorem full_database_cap (branch : Bool) (n k : ℕ) (A : ℕ → RefColumn) (w : Fin k → DNA) :
    fullDatabase branch n k A w ≤ (85/106 : ℚ≥0)^k := by
  unfold fullDatabase
  apply Finset.sup_le
  intro leaf _
  apply Finset.sup_le
  intro j _
  calc
    _ ≤ ∏ _ : Fin k, (85/106 : ℚ≥0) := by
      apply Finset.prod_le_prod
      intro t _
      cases branch <;> exact posterior_cap leaf _ _ _ _
    _ = _ := by simp [div_pow]

theorem covered_saturates (k N : ℕ) (hk : 0 < k) (A : Fin N → Fin k → RefColumn)
    (hA : covered (unanimousBlock k) A) : saturated k N A := by
  intro branch w
  obtain ⟨b,hb⟩ := hA w
  apply le_antisymm (full_database_cap branch _ _ _ _)
  have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt b.isLt)
  rw [Nat.succ_mul] at hmul
  have hj : b.val*k < N*k+1-k := by omega
  have hs : (∏ t : Fin k, colPosterior false branch
      (flatColumn k N A (b.val*k+t.val)) (w t)) = (85/106 : ℚ≥0)^k := by
    simp_rw [flat_column_at k N hk A b,hb]
    cases branch <;> simp [colPosterior,unanimousBlock,unanimous,posterior_unanimous,div_pow]
  rw [← hs]
  unfold fullDatabase
  refine le_trans ?_ (Finset.le_sup (f := fun leaf : Bool =>
    (Finset.range (N*k+1-k)).sup fun j => ∏ t : Fin k,
      colPosterior leaf branch (flatColumn k N A (j+t.val)) (w t)) (Finset.mem_univ false))
  exact Finset.le_sup (f := fun j => ∏ t : Fin k,
    colPosterior false branch (flatColumn k N A (j+t.val)) (w t)) (Finset.mem_range.mpr hj)

theorem unanimous_block_mass (k : ℕ) (w : Fin k → DNA) :
    iid refProb k (unanimousBlock k w) = (53/2048 : ℚ≥0)^k := by
  simp [iid,unanimousBlock,ref_prob_unanimous,div_pow]

theorem reference_sample_total (k N : ℕ) :
    (∑ A : Fin N → Fin k → RefColumn, iid (iid refProb k) N A) = 1 := by
  rw [iid_total,iid_total,ref_prob_total,one_pow,one_pow]

theorem uncovered_probability (k N : ℕ) :
    eventMass (iid (iid refProb k) N) (fun A => ¬ covered (unanimousBlock k) A) ≤
      failureBound k N := by
  have hp : (∑ x : Fin k → RefColumn, iid refProb k x) = 1 := by
    rw [iid_total,ref_prob_total,one_pow]
  simpa [failureBound] using coupon_failure (iid refProb k) hp
    (unanimousBlock k) ((53/2048 : ℚ≥0)^k) (unanimous_block_mass k) N

theorem saturation_probability (k N : ℕ) (hk : 0 < k) :
    eventMass (iid (iid refProb k) N) (fun A => ¬ saturated k N A) ≤ failureBound k N := by
  apply le_trans _ (uncovered_probability k N)
  apply event_mono
  intro A hnot hcover
  exact hnot (covered_saturates k N hk A hcover)

theorem conditional_read_total (branch : Bool) (k N : ℕ)
    (A : Fin N → Fin k → RefColumn) :
    (∑ q : Fin N → Fin k → DNA, conditionalRead branch k N A q) = 1 := by
  unfold conditionalRead
  rw [← Fintype.prod_sum (fun b (q : Fin k → DNA) => ∏ t : Fin k, colPosterior true branch (A b t) (q t))]
  apply Finset.prod_eq_one
  intro b _
  rw [← Fintype.prod_sum (fun t a => colPosterior true branch (A b t) a)]
  simp_rw [col_posterior_total]
  simp

theorem joint_reference_marginal (branch : Bool) (k N : ℕ)
    (A : Fin N → Fin k → RefColumn) :
    (∑ q : Fin N → Fin k → DNA, jointRead branch k N (A,q)) =
      iid (iid refProb k) N A := by
  dsimp only [jointRead]
  rw [← Finset.mul_sum,conditional_read_total,mul_one]

theorem joint_read_total (branch : Bool) (k N : ℕ) :
    (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), jointRead branch k N z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [joint_reference_marginal]
  exact reference_sample_total k N

theorem decision_event_lower {A Q : Type*} [Fintype A] [Fintype Q]
    (p q : A × Q → ℚ≥0) (r : A → ℚ≥0) (E : A → Prop)
    (decision : A × Q → Bool) (tie : A → Bool)
    (hp : ∀ a, (∑ x : Q, p (a,x)) = r a)
    (hq : ∀ a, (∑ x : Q, q (a,x)) = r a)
    (hd : ∀ a, E a → ∀ x, decision (a,x) = tie a) :
    eventMass r E / 2 ≤ decisionRisk p q decision := by
  classical
  unfold eventMass decisionRisk
  rw [Fintype.sum_prod_type]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro a _
  by_cases he : E a
  · have hs : (∑ x : Q, if decision (a,x) then q (a,x) else p (a,x)) = r a := by
      simp_rw [hd a he]
      cases ht : tie a <;> simp [ht,hp a,hq a]
    simp [he,hs]
  · simp [he]

set_option maxHeartbeats 900000 in
theorem tied_saturation_risk (k N : ℕ) (hk : 0 < k)
    (decision : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA) → Bool)
    (tie : (Fin N → Fin k → RefColumn) → Bool)
    (hd : ∀ A, saturated k N A → ∀ q, decision (A,q) = tie A) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N) decision + failureBound k N := by
  have hl := decision_event_lower (jointRead false k N) (jointRead true k N)
    (iid (iid refProb k) N) (saturated k N) decision tie
    (joint_reference_marginal false k N) (joint_reference_marginal true k N) hd
  have hdouble : eventMass (iid (iid refProb k) N) (saturated k N) ≤
      2 * decisionRisk (jointRead false k N) (jointRead true k N) decision := by
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℚ≥0) < 2)).mp hl
  have hs := event_complement (iid (iid refProb k) N) (saturated k N)
  rw [reference_sample_total] at hs
  calc
    1 = eventMass (iid (iid refProb k) N) (saturated k N) +
        eventMass (iid (iid refProb k) N) (fun A => ¬ saturated k N A) := hs.symm
    _ ≤ eventMass (iid (iid refProb k) N) (saturated k N) + failureBound k N :=
      add_le_add_right (saturation_probability k N hk) _
    _ ≤ _ := add_le_add_left hdouble _

theorem joint_read_product (branch : Bool) (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) :
    jointRead branch k N z =
      ∏ b : Fin N, ∏ t : Fin k, refProb (z.1 b t) * colPosterior true branch (z.1 b t) (z.2 b t) := by
  simp [jointRead,iid,conditionalRead,Finset.prod_mul_distrib]

set_option maxHeartbeats 12000000 in
theorem site_envelope_certificate (c : RefColumn) (a : DNA) :
    siteP c a * siteQ c a ≤ siteEnvelope c a ^ 2 := by
  rcases c with ⟨x,y,z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases a <;>
    norm_num [siteP,siteQ,siteEnvelope,refProb,colPosterior,posterior,leafMass,
      midpointMass,referenceMass,kernel,doubleKernel,budget,Fin.sum_univ_succ] <;> decide +kernel

set_option maxHeartbeats 12000000 in
theorem site_envelope_total : (∑ c : RefColumn, ∑ a : DNA, siteEnvelope c a) = 1023/1024 := by
  norm_num [Fintype.sum_prod_type,siteP,siteQ,siteEnvelope,refProb,colPosterior,
    posterior,leafMass,midpointMass,referenceMass,kernel,doubleKernel,budget,Fin.sum_univ_succ]

theorem product_envelope {I : Type*} [Fintype I] (p q c : I → ℚ≥0)
    (h : ∀ i, p i * q i ≤ c i ^ 2) :
    (∏ i : I, p i) * (∏ i : I, q i) ≤ (∏ i : I, c i)^2 := by
  rw [← Finset.prod_mul_distrib]
  exact le_trans (Finset.prod_le_prod fun i _ => h i) (le_of_eq (Finset.prod_pow _ _ _))

theorem sample_envelope_certificate (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) :
    jointRead false k N z * jointRead true k N z ≤ sampleEnvelope k N z ^ 2 := by
  rw [joint_read_product,joint_read_product]
  change (∏ b : Fin N, ∏ t : Fin k, siteP (z.1 b t) (z.2 b t)) *
    (∏ b : Fin N, ∏ t : Fin k, siteQ (z.1 b t) (z.2 b t)) ≤ _
  exact product_envelope _ _ _ fun b =>
    product_envelope _ _ _ fun t => site_envelope_certificate (z.1 b t) (z.2 b t)

theorem sample_envelope_total (k N : ℕ) :
    (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), sampleEnvelope k N z) =
      (1023/1024 : ℚ≥0)^(k*N) := by
  unfold sampleEnvelope
  rw [Fintype.sum_prod_type]
  have hq (A : Fin N → Fin k → RefColumn) :
      (∑ q : Fin N → Fin k → DNA, ∏ b : Fin N, ∏ t : Fin k, siteEnvelope (A b t) (q b t)) =
        ∏ b : Fin N, ∏ t : Fin k, ∑ a : DNA, siteEnvelope (A b t) a := by
    rw [← Fintype.prod_sum (fun b (q : Fin k → DNA) => ∏ t : Fin k, siteEnvelope (A b t) (q t))]
    apply Finset.prod_congr rfl
    intro b _
    rw [← Fintype.prod_sum (fun t a => siteEnvelope (A b t) a)]
  simp_rw [hq]
  rw [← Fintype.sum_pow (fun A : Fin k → RefColumn => ∏ t, ∑ a, siteEnvelope (A t) a) N,
    ← Fintype.sum_pow (fun c => ∑ a, siteEnvelope c a) k,site_envelope_total,← pow_mul]

theorem unconditional_bayes_bound (k N : ℕ) :
    bayesRisk (jointRead false k N) (jointRead true k N) ≤ (1023/1024 : ℚ≥0)^(k*N)/2 := by
  unfold bayesRisk
  calc
    _ ≤ (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), sampleEnvelope k N z) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun z _ => min_le_envelope _ _ _ (sample_envelope_certificate k N z)
    _ = _ := by rw [sample_envelope_total]

end
end Collinear.JC
