module

public import FourState.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

public section
namespace FourState

open scoped BigOperators

private theorem sign_symm (a b : State) : sign a b = sign b a := by
  simp only [sign, mul_comm]

private theorem sign_zero (a : State) : sign a 0 = 1 := by simp [sign]

private theorem sign_add (a b c : State) :
    sign a (b+c) = sign a b * sign a c := by
  obtain ⟨a,b'⟩ := a
  obtain ⟨c',d⟩ := b
  obtain ⟨e,f⟩ := c
  fin_cases a <;> fin_cases b' <;> fin_cases c' <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [sign]

private theorem sign_sum {A : Type*} (s : Finset A) (a : State) (f : A → State) :
    sign a (∑ j ∈ s, f j) = ∏ j ∈ s, sign a (f j) := by
  classical induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert j s hj ih => simp [hj, sign_add, ih]

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- Theorem 1(a). Translation by the splits equals direct summation along the paths. -/
theorem path_bridge [DecidableEq E] (paths : I → Finset E) (z : E → State) (i : I) :
    pattern (sidesOfPaths paths) z i = ∑ e ∈ paths i, z e := by
  simp [pattern, sidesOfPaths, Finset.sum_ite_mem]

/-- Theorem 1(b). Each cut contributes its aggregate frequency, for every edge assignment. -/
theorem cut_identity (side : E → Finset I) (z : E → State) (u : I → State) :
    kernel u (pattern side z) = ∏ e, sign (cut side u e) (z e) := by
  classical
  simp only [kernel, pattern, sign_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  rw [sign_symm, cut, sign_sum]
  simp only [apply_ite (sign _), sign_zero, Finset.prod_ite_mem, Finset.univ_inter]
  apply Finset.prod_congr rfl
  intro i _
  exact sign_symm _ _

/-- Theorem 2(a). The joint edge law can include arbitrary dependence. -/
theorem joint_transform [DecidableEq E] (side : E → Finset I) (w : (E → State) → ℝ) (u : I → State) :
    spectrum (siteTable side w) u = ∑ z, w z * ∏ e, sign (cut side u e) (z e) := by
  classical
  simp only [spectrum, siteTable, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_mul, cut_identity]

/-- Theorem 2(b). Independent edge increments give one four-point factor per cut. -/
theorem edge_product [DecidableEq E] (side : E → Finset I) (p : E → State → ℝ) (u : I → State) :
    spectrum (siteTable side (fun z => ∏ e, p e (z e))) u =
      ∏ e, ∑ g, p e g * sign (cut side u e) g := by
  classical
  rw [joint_transform, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private theorem sign_orthog (x y : State) :
    (∑ a : State, sign x a * sign a y) = if x = y then 4 else 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, sign]

/-- Theorem 3. Applying the joint transform twice recovers the full site table up to its size. -/
theorem inversion (p : (I → State) → ℝ) (x : I → State) :
    spectrum (spectrum p) x = 4 ^ Fintype.card I * p x := by
  classical
  simp only [spectrum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have orth (y : I → State) :
      (∑ u, kernel u y * kernel x u) = if y = x then (4 : ℝ) ^ Fintype.card I else 0 := by
    simp only [kernel, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => sign a (y i) * sign (x i) a)]
    simp_rw [mul_comm (sign _ (y _)), sign_orthog]
    by_cases h : y = x
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right (Ne.symm hi)
  simp only [mul_assoc, ← Finset.mul_sum, orth]
  simp [mul_ite, mul_comm]

/-- Theorem 4. The equality partition and the orbit under renaming a finite alphabet
carry exactly the same information. The observed taxa may be arbitrary. -/
theorem partition_iff_permutation {J A : Type*} [Finite A] (x y : J → A) :
    SamePartition x y ↔ ∃ σ : Equiv.Perm A, ∀ i, σ (x i) = y i := by
  classical
  constructor
  · intro h
    let rep (v : Set.range x) := v.property.choose
    have hx (v : Set.range x) : x (rep v) = v.val := v.property.choose_spec
    let f (v : Set.range x) := y (rep v)
    have hf : Function.Injective f := by
      intro v v' he
      apply Subtype.ext
      rw [← hx v, ← hx v']
      exact (h _ _).mpr he
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
    refine ⟨σ, fun i => ?_⟩
    let v : Set.range x := ⟨x i,i,rfl⟩
    exact (hσ v).trans ((h _ _).mp (hx v))
  · rintro ⟨σ, h⟩ i j
    rw [← h i, ← h j, σ.injective.eq_iff]

private theorem two_signs (a : State) (h : a ≠ 0) :
    ∃ b c : State, b ≠ 0 ∧ c ≠ 0 ∧ sign a b = 1 ∧ sign a c = -1 := by
  obtain ⟨a,b⟩ := a
  fin_cases a <;> fin_cases b
  · exact (h rfl).elim
  · exact ⟨(1,0), (0,1), by decide, by decide, by norm_num [sign], by norm_num [sign]⟩
  · exact ⟨(0,1), (1,0), by decide, by decide, by norm_num [sign], by norm_num [sign]⟩
  · exact ⟨(1,1), (1,0), by decide, by decide, by norm_num [sign], by norm_num [sign]⟩

omit [DecidableEq I] in
/-- Theorem 5. Only the constant joint character can be read from every unlabelled site partition. -/
theorem observable_iff_zero (u : I → State) : PartitionObservable u ↔ u = 0 := by
  classical
  constructor
  · intro hu
    by_contra hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    obtain ⟨b,c,hb,hc,sb,sc⟩ := two_signs (u i) hi
    let atLeaf (g : State) (j : I) := if j = i then g else 0
    have h0 : Equiv.swap b c 0 = 0 := Equiv.swap_apply_of_ne_of_ne hb.symm hc.symm
    have hp : SamePartition (anchored (atLeaf b)) (anchored (atLeaf c)) := by
      apply (partition_iff_permutation _ _).2
      refine ⟨Equiv.swap b c, ?_⟩
      rintro (_ | j)
      · exact h0
      · by_cases hj : j = i <;> simp [anchored, atLeaf, hj, h0]
    have eval (g : State) : kernel u (atLeaf g) = sign (u i) g := by
      simp [kernel, atLeaf, apply_ite (sign _), sign_zero]
    have hh := hu _ _ hp
    rw [eval, eval, sb, sc] at hh
    norm_num at hh
  · rintro rfl x y _
    simp [kernel, sign]

private noncomputable def bonus {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) : ℝ :=
  (1 + if b = a then 1 else 0) / (Fintype.card A + 1)

private theorem bonus_pos {A : Type*} [Fintype A] [DecidableEq A] (a b : A) :
    0 < bonus a b := by
  unfold bonus
  split <;> positivity

private theorem bonus_mean {A : Type*} [Fintype A] [DecidableEq A] (a : A) (f : A → ℝ) :
    (∑ b, bonus a b * f b) = ((∑ b, f b) + f a) / (Fintype.card A + 1) := by
  simp only [bonus, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, one_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib]
  simp

omit [Fintype I] [DecidableEq I] in
private theorem code_eq {x y : I → State} :
    code x = code y ↔ SamePartition (anchored x) (anchored y) := by
  constructor
  · intro h i j
    simpa [code] using congrFun h (i,j)
  · intro h
    funext ⟨i,j⟩
    simp [code, h i j]

omit [Fintype I] [DecidableEq I] in
/-- Theorem 6(a). A function is constant on equality partitions iff it is a function
of the observed Boolean relation. -/
theorem factors_iff (f : (I → State) → ℝ) :
    (∃ h : Code I → ℝ, ∀ x, f x = h (code x)) ↔
      ∀ x y, SamePartition (anchored x) (anchored y) → f x = f y := by
  classical
  constructor
  · rintro ⟨h, hf⟩ x y hxy
    rw [hf x, hf y, code_eq.mpr hxy]
  · intro hf
    let h (k : Code I) := if hk : ∃ x, code x = k then f hk.choose else 0
    refine ⟨h, fun x => ?_⟩
    have hw : ∃ y, code y = code x := ⟨x, rfl⟩
    simp only [h, dite_eq_left hw]
    exact hf _ _ (code_eq.mp hw.choose_spec.symm)

/-- Theorem 6(b). A bin score can be evaluated by a weighted sum over the histogram. -/
theorem bin_evaluation (p : (I → State) → ℝ) (h : Code I → ℝ) :
    ∑ x, p x * h (code x) = ∑ k, bins p k * h k := by
  classical
  simp only [bins, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem bins_eq {p q : (I → State) → ℝ} (he : partitionMass p = partitionMass q) :
    bins p = bins q := by
  classical
  funext k
  by_cases hk : ∃ x, k = code x
  · obtain ⟨x, rfl⟩ := hk
    have bridge (w : (I → State) → ℝ) : bins w (code x) = partitionMass w x := by
      simp [bins, partitionMass, eq_comm (b := code x), code_eq]
    rw [bridge, bridge, he]
  · push Not at hk
    simp [bins, fun x => (hk x).symm]

/-- Theorem 6(c). A linear statistic is identifiable on all positive site laws
if and only if its single-site values are constant on partition bins. -/
theorem all_linear_statistics (f : (I → State) → ℝ) :
    Identifiable f ↔ ∀ x y, SamePartition (anchored x) (anchored y) → f x = f y := by
  classical
  constructor
  · intro h x y hxy
    have total (x : I → State) : ∑ z, bonus x z = 1 := by
      have hn : (4 : ℝ) ^ Fintype.card I + 1 ≠ 0 := by positivity
      simpa [div_self hn] using bonus_mean x (fun _ => (1:ℝ))
    have hm : partitionMass (bonus x) = partitionMass (bonus y) := by
      funext r
      let f (z : I → State) : ℝ := if SamePartition (anchored r) (anchored z) then 1 else 0
      have mass (a : I → State) : partitionMass (bonus a) r = ∑ z, bonus a z * f z := by
        simp [partitionMass, f, mul_ite]
      have he : SamePartition (anchored r) (anchored x) ↔
          SamePartition (anchored r) (anchored y) :=
        ⟨fun hx i j => (hx i j).trans (hxy i j), fun hy i j => (hy i j).trans (hxy i j).symm⟩
      rw [mass, mass, bonus_mean, bonus_mean]
      simp [f, he]
    have he := h _ _ (bonus_pos x) (bonus_pos y) (total x) (total y) hm
    simp only [bonus_mean] at he
    have hd : (Fintype.card (I → State) : ℝ) + 1 ≠ 0 := by positivity
    exact add_left_cancel ((div_left_inj₀ hd).mp he)
  · intro hc p q _ _ _ _ he
    obtain ⟨h, hf⟩ := (factors_iff f).2 hc
    simp_rw [hf, bin_evaluation, bins_eq he]

/-- Theorem 6(d). Uniform bin averaging yields an identifiable score and fixes
precisely the identifiable scores. -/
theorem bin_average_projection (f : (I → State) → ℝ) :
    Identifiable (binAverage f) ∧ (binAverage f = f ↔ Identifiable f) := by
  classical
  have ha : Identifiable (binAverage f) := (all_linear_statistics _).2 (by
    intro x y h
    simp [binAverage, code_eq.mpr h])
  refine ⟨ha, ⟨fun h => h ▸ ha, ?_⟩⟩
  intro hf
  funext x
  have hm : bins f (code x) = f x * bins (fun _ => 1) (code x) := by
    simp only [bins, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : code y = code x
    · simp [h, (all_linear_statistics _).mp hf _ _ (code_eq.mp h)]
    · simp [h]
  have hp : 0 < bins (fun _ => 1) (code x) := by
    unfold bins
    apply Finset.sum_pos'
    · intro y _
      split <;> norm_num
    · exact ⟨x, Finset.mem_univ x, by simp⟩
  exact (div_eq_iff hp.ne').2 hm

/-- Theorem 7. Even among strictly positive probability tables, the partition histogram
determines a single spectral coordinate for every law exactly at frequency zero. -/
theorem histogram_determines_iff (u : I → State) :
    (∀ p q : (I → State) → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) →
      (∑ x, p x) = 1 → (∑ x, q x) = 1 → partitionMass p = partitionMass q →
      spectrum p u = spectrum q u) ↔ u = 0 := by
  change Identifiable (kernel u) ↔ u = 0
  exact (all_linear_statistics (kernel u)).trans (observable_iff_zero u)

end FourState
