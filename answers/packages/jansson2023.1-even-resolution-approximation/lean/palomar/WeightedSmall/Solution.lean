import Mathlib

namespace WeightedSmallChallenge
open scoped BigOperators

def baseDisplays (a b c : ℕ) : Prop :=
  (a = b ∧ a ≠ c) ∨ (a ≠ b ∧ c < a ∧ c < b)

instance (a b c : ℕ) : Decidable (baseDisplays a b c) :=
  inferInstanceAs (Decidable ((a = b ∧ a ≠ c) ∨ (a ≠ b ∧ c < a ∧ c < b)))

noncomputable def baseKernel (a b c : ℕ) : ℝ :=
  if baseDisplays a b c then 1 else 0

abbrev EvenSlot (h : ℕ) := Fin h ⊕ Bool

def macroIndex {h : ℕ} : EvenSlot h → ℕ
  | .inl i => i.val
  | .inr _ => h

noncomputable def evenKernel {h : ℕ} (a b c : EvenSlot h) : ℝ :=
  baseKernel (macroIndex a) (macroIndex b) (macroIndex c) +
    if a = .inr true ∧ b = .inr true ∧ c = .inr false then 1 else 0

noncomputable def mean {σ : Type*} [Fintype σ]
    (p : σ → ℝ) (K : σ → σ → σ → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, p a * p b * p c * K a b c

noncomputable def evenMass (h : ℕ) (c a b : ℝ) : EvenSlot h → ℝ
  | .inl _ => c
  | .inr false => a
  | .inr true => b

noncomputable def denominator (h : ℕ) : ℝ := h * Real.sqrt 5 + 3
noncomputable def evenRatio (h : ℕ) : ℝ := (1 - 5 / denominator h ^ 2) / 3
noncomputable def oddRatio (k : ℕ) : ℝ := (1 - 1 / (k : ℝ)^2) / 3
noncomputable def optimalEvenMass (h : ℕ) : EvenSlot h → ℝ :=
  evenMass h (Real.sqrt 5 / denominator h) (1 / denominator h)
    (2 / denominator h)

structure Triplet (α : Type*) where
  left : α
  right : α
  out : α
  left_ne_right : left ≠ right
  left_ne_out : left ≠ out
  right_ne_out : right ≠ out

def StochasticRows {α σ : Type*} [Fintype σ] (d : α → σ → ℝ) : Prop :=
  (∀ x s, 0 ≤ d x s) ∧ ∀ x, ∑ s, d x s = 1

noncomputable def dirac {σ : Type*} [DecidableEq σ] (s t : σ) : ℝ :=
  if t = s then 1 else 0

noncomputable def localMean {α σ : Type*} [Fintype σ]
    (K : σ → σ → σ → ℝ) (d : α → σ → ℝ) (r : Triplet α) : ℝ :=
  ∑ a, ∑ b, ∑ c, d r.left a * d r.right b * d r.out c * K a b c

noncomputable def potential {α σ ι : Type*} [Fintype σ] [Fintype ι]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (d : α → σ → ℝ) : ℝ := ∑ i, w i * localMean K d (rows i)

noncomputable def score {α σ ι : Type*} [Fintype ι]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (f : α → σ) : ℝ :=
  ∑ i, w i * K (f (rows i).left) (f (rows i).right) (f (rows i).out)

noncomputable def bucket {α : Type*} [Fintype α] (f : α → ℕ) (i : ℕ) : Finset α :=
  Finset.univ.filter (fun x => f x = i)

noncomputable def suffix {α : Type*} [Fintype α] (f : α → ℕ) (i : ℕ) : Finset α :=
  Finset.univ.filter (fun x => i ≤ f x)

noncomputable def baseClusters {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : Finset (Finset α) :=
  (Finset.range k).image (bucket f) ∪
    (Finset.range (k - 1)).image (suffix f)

def Laminar {α : Type*} (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def clusterDisplays {α : Type*} (H : Finset (Finset α)) (r : Triplet α) : Prop :=
  ∃ C ∈ H, r.left ∈ C ∧ r.right ∈ C ∧ r.out ∉ C

noncomputable def clusterScore {α ι : Type*} [Fintype ι]
    (H : Finset (Finset α)) (rows : ι → Triplet α) (w : ι → ℝ) : ℝ := by
  classical
  exact ∑ i,w i*(if clusterDisplays H (rows i) then 1 else 0)

noncomputable def evenClusters {α : Type*} [Fintype α] [DecidableEq α] {h : ℕ}
    (f : α → EvenSlot h) : Finset (Finset α) :=
  insert (Finset.univ.filter (fun x => f x = .inr true))
    (baseClusters (h + 1) (macroIndex ∘ f))

open scoped BigOperators

theorem base_cyclic (a b c : ℕ) :
    baseKernel a b c + baseKernel b c a + baseKernel c a b =
      if a = b ∧ b = c then 0 else 1 := by
  unfold baseKernel
  split_ifs <;> simp only [baseDisplays] at * <;> norm_num at * <;> omega

theorem base_symmetric (a b c : ℕ) : baseKernel a b c = baseKernel b a c := by
  have h : baseDisplays a b c ↔ baseDisplays b a c := by
    unfold baseDisplays
    omega
  simp only [baseKernel,h]

theorem mean_cyclic {σ : Type*} [Fintype σ]
    (p : σ → ℝ) (K : σ → σ → σ → ℝ) :
    mean p (fun a b c => K b c a) = mean p K := by
  classical
  unfold mean
  rw [Finset.sum_comm]
  congr 1
  ext b
  rw [Finset.sum_comm]
  congr 1
  ext c
  congr 1
  ext a
  ring

theorem mean_add {σ : Type*} [Fintype σ]
    (p : σ → ℝ) (K L : σ → σ → σ → ℝ) :
    mean p (fun a b c => K a b c + L a b c) = mean p K + mean p L := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem base_moment {k : ℕ} (p : Fin k → ℝ) :
    3 * mean p (fun a b c => baseKernel a.val b.val c.val) =
      (∑ i, p i)^3 - ∑ i, (p i)^3 := by
  classical
  let K := fun a b c : Fin k => baseKernel a.val b.val c.val
  have cyc := mean_cyclic p K
  have cyc2 := mean_cyclic p (fun a b c => K b c a)
  have hcyc : mean p (fun a b c => K a b c + K b c a + K c a b) =
      3 * mean p K := by
    simp only [mean_add, cyc2, cyc]
    ring
  have hpoint (a b c : Fin k) : K a b c + K b c a + K c a b =
      1 - if a = b ∧ b = c then 1 else 0 := by
    dsimp [K]
    rw [base_cyclic]
    by_cases h : a = b ∧ b = c
    · rcases h with ⟨rfl,rfl⟩; simp
    · have hv : ¬(a.val = b.val ∧ b.val = c.val) := by
        simpa only [Fin.ext_iff] using h
      simp [h,hv]
  rw [← hcyc]
  simp_rw [hpoint]
  unfold mean
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have htotal : (∑ a, ∑ b, ∑ c, p a * p b * p c) = (∑ i, p i)^3 := by
    calc
      _ = (∑ a, ∑ b, p a * p b) * ∑ c, p c := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = (∑ i, p i)^3 := by
        rw [pow_succ, pow_two]
        have hpair : (∑ a, ∑ b, p a * p b) = (∑ a, p a) * (∑ b, p b) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
        rw [hpair]
  have hdiag : (∑ a, ∑ b, ∑ c,
      p a * p b * p c * (if a = b ∧ b = c then (1 : ℝ) else 0)) =
      ∑ i, (p i)^3 := by
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [show ∀ b c : Fin k, (a = b ∧ b = c) ↔ (b = a ∧ c = a) by
      intro b c; constructor <;> rintro ⟨rfl,rfl⟩ <;> simp]
    simp [ite_and, pow_succ, mul_assoc]
  rw [htotal,hdiag]

theorem odd_moment {k : ℕ} (hk : 0 < k) :
    mean (fun _ : Fin k => (1 : ℝ) / k)
      (fun a b c => baseKernel a.val b.val c.val) = oddRatio k := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := base_moment (fun _ : Fin k => (1 : ℝ) / k)
  have hsum : (∑ _ : Fin k,(1 : ℝ)/k)=1 := by simp [hkR]
  have hc : (∑ _ : Fin k,((1 : ℝ)/k)^3)=1/(k : ℝ)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hkR] <;> ring
  rw [hsum,hc] at h
  unfold oddRatio
  linarith

theorem push_mass {h : ℕ} (c a b : ℝ) (F : ℕ → ℝ) :
    (∑ s : EvenSlot h, evenMass h c a b s * F (macroIndex s)) =
      (∑ i : Fin h, c * F i.val) + (a+b) * F h := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, evenMass, macroIndex]
  ring

theorem even_moment (h : ℕ) (c a b : ℝ) (hsum : h*c+a+b=1) :
    3 * mean (evenMass h c a b) evenKernel =
      1 - h*c^3 - (a+b)^3 + 3*a*b^2 := by
  classical
  let P : Fin (h+1) → ℝ := Fin.lastCases (a+b) (fun _ => c)
  have push (F : ℕ → ℝ) :
      (∑ s : EvenSlot h, evenMass h c a b s * F (macroIndex s)) =
        ∑ i : Fin (h+1), P i * F i.val := by
    rw [push_mass, Fin.sum_univ_castSucc]
    simp [P]
  have hbase : mean (evenMass h c a b)
      (fun s t u => baseKernel (macroIndex s) (macroIndex t) (macroIndex u)) =
      mean P (fun i j k => baseKernel i.val j.val k.val) := by
    unfold mean
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [push]
    calc
      _ = ∑ s, evenMass h c a b s * ∑ j, P j * ∑ k, P k *
          baseKernel (macroIndex s) j.val k.val := by
        apply Finset.sum_congr rfl
        intro s _
        rw [push (fun t => ∑ k, P k * baseKernel (macroIndex s) t k.val)]
      _ = _ := push (fun s => ∑ j, P j * ∑ k, P k * baseKernel s j.val k.val)
  have hbonus : mean (evenMass h c a b)
      (fun s t u => if s = Sum.inr true ∧ t = Sum.inr true ∧
          u = Sum.inr false then 1 else 0) = a*b^2 := by
    simp [mean, Fintype.sum_sum_type, Fintype.sum_bool, evenMass, pow_two]
    ring
  have hm := base_moment P
  have hP : (∑ i, P i) = 1 := by
    rw [Fin.sum_univ_castSucc]
    simpa [P,add_assoc] using hsum
  have hPc : (∑ i, (P i)^3) = h*c^3+(a+b)^3 := by
    rw [Fin.sum_univ_castSucc]
    simp [P]
  change 3 * mean (evenMass h c a b) (fun s t u =>
    baseKernel (macroIndex s) (macroIndex t) (macroIndex u) +
      if s = Sum.inr true ∧ t = Sum.inr true ∧ u = Sum.inr false then 1 else 0) = _
  rw [mean_add, hbase, hbonus, mul_add, hm, hP,hPc]
  ring

theorem denominator_pos (h : ℕ) : 0 < denominator h := by
  unfold denominator
  positivity

theorem optimal_even_stochastic (h : ℕ) :
    (∀ s, 0 ≤ optimalEvenMass h s) ∧ ∑ s, optimalEvenMass h s = 1 := by
  have hd := denominator_pos h
  constructor
  · intro s
    rcases s with i | b
    · simp [optimalEvenMass,evenMass]; positivity
    · cases b <;> simp [optimalEvenMass,evenMass] <;> positivity
  · simp [optimalEvenMass, evenMass, Fintype.sum_sum_type,
      Fintype.sum_bool, denominator]
    have hd' : (h : ℝ)*Real.sqrt 5+3 ≠ 0 := ne_of_gt hd
    field_simp [hd'] <;> ring

theorem optimal_even_moment (h : ℕ) :
    mean (optimalEvenMass h) evenKernel = evenRatio h := by
  have hs : (Real.sqrt (5 : ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt (5 : ℝ))^3=5*Real.sqrt 5 := by
    calc
      _ = (Real.sqrt (5 : ℝ))^2*Real.sqrt 5 := by ring
      _ = _ := by rw [hs]
  have hd : denominator h ≠ 0 := ne_of_gt (denominator_pos h)
  have hn : (h : ℝ)*(Real.sqrt 5/denominator h) +
      1/denominator h+2/denominator h=1 := by
    field_simp [hd] <;> simp [denominator] <;> ring
  have hm := even_moment h (Real.sqrt 5/denominator h)
    (1/denominator h) (2/denominator h) hn
  change 3*mean (optimalEvenMass h) evenKernel = _ at hm
  have hu : 1-(h : ℝ)*(Real.sqrt 5/denominator h)^3-
      (1/denominator h+2/denominator h)^3+
      3*(1/denominator h)*(2/denominator h)^2 =
      1-5/denominator h^2 := by
    have hnum : (h : ℝ)*(Real.sqrt 5)^3+15=5*denominator h := by
      rw [hs3]
      unfold denominator
      ring
    calc
      _ = 1-((h : ℝ)*(Real.sqrt 5)^3+15)/denominator h^3 := by
        field_simp [hd] <;> ring
      _ = 1-(5*denominator h)/denominator h^3 := by rw [hnum]
      _ = _ := by field_simp [hd] <;> ring
  rw [hu] at hm
  unfold evenRatio
  linarith

theorem even_strict_improvement (h : ℕ) : oddRatio (h+1) < evenRatio h := by
  have hs : (Real.sqrt (5 : ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs3 : Real.sqrt (5 : ℝ) < 3 := by nlinarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hd := denominator_pos h
  have hp : (0 : ℝ) < h+1 := by positivity
  have hd2 : 5*((h : ℝ)+1)^2 < denominator h^2 := by
    unfold denominator
    nlinarith [mul_nonneg hh (show 0 < 6*Real.sqrt (5 : ℝ)-10 by nlinarith).le]
  unfold oddRatio evenRatio
  push_cast
  have hfrac : 5/denominator h^2 < 1/((h : ℝ)+1)^2 := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hp)).2
    simpa using hd2
  linarith

theorem two_node_ratio : evenRatio 0 = 4/27 := by
  norm_num [evenRatio,denominator]

open scoped BigOperators

theorem dirac_stochastic {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : α → σ) : StochasticRows (fun x => dirac (f x)) := by
  constructor
  · intro x s; simp only [dirac]; split_ifs <;> norm_num
  · intro x; simp [dirac]

theorem update_stochastic {α σ : Type*} [Fintype σ] [DecidableEq α]
    [DecidableEq σ] {d : α → σ → ℝ} (hd : StochasticRows d) (x : α) (s : σ) :
    StochasticRows (Function.update d x (dirac s)) := by
  constructor
  · intro y t
    by_cases h : y=x
    · subst y
      simp only [Function.update_self,dirac]
      split_ifs <;> norm_num
    · simpa [Function.update_of_ne h] using hd.1 y t
  · intro y
    by_cases h : y=x
    · subst y; simp [dirac]
    · simpa [Function.update_of_ne h] using hd.2 y

theorem local_update_average {α σ : Type*} [Fintype σ] [DecidableEq α]
    [DecidableEq σ] (K : σ → σ → σ → ℝ) (r : Triplet α)
    (d : α → σ → ℝ) (hd : StochasticRows d) (x : α) :
    (∑ s, d x s * localMean K (Function.update d x (dirac s)) r) =
      localMean K d r := by
  classical
  by_cases hl : r.left=x
  · subst x
    have hr : r.right ≠ r.left := r.left_ne_right.symm
    have ho : r.out ≠ r.left := r.left_ne_out.symm
    simp [localMean,Function.update_of_ne hr,Function.update_of_ne ho,dirac,
      Finset.mul_sum,mul_assoc]
  by_cases hr : r.right=x
  · subst x
    have ho : r.out ≠ r.right := r.right_ne_out.symm
    unfold localMean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Function.update_of_ne hl, Function.update_of_ne ho, Function.update_self, dirac]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  by_cases ho : r.out=x
  · subst x
    simp only [localMean,Function.update_of_ne hl,Function.update_of_ne hr,
      Function.update_self,dirac]
    simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp only [localMean,Function.update_of_ne hl,Function.update_of_ne hr,
      Function.update_of_ne ho]
    rw [← Finset.sum_mul,hd.2 x,one_mul]

theorem potential_update_average {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq α] [DecidableEq σ] (K : σ → σ → σ → ℝ)
    (rows : ι → Triplet α) (w : ι → ℝ) (d : α → σ → ℝ)
    (hd : StochasticRows d) (x : α) :
    (∑ s, d x s * potential K rows w (Function.update d x (dirac s))) =
      potential K rows w d := by
  unfold potential
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ s, d x s * (w i *
      localMean K (Function.update d x (dirac s)) (rows i)) =
      w i * (d x s * localMean K (Function.update d x (dirac s)) (rows i)) by
        intro s; ring]
  rw [← Finset.mul_sum,local_update_average K (rows i) d hd x]

theorem weighted_average_le_max {σ : Type*} [Fintype σ] [Nonempty σ]
    (p v : σ → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s,p s=1) :
    ∃ s, (∑ t,p t*v t) ≤ v s := by
  classical
  obtain ⟨s,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset σ)
    v Finset.univ_nonempty
  refine ⟨s,?_⟩
  calc
    ∑ t,p t*v t ≤ ∑ t,p t*v s := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hmax t (Finset.mem_univ t)) (hp t)
    _ = v s := by rw [← Finset.sum_mul,hs,one_mul]

theorem coordinate_step {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (d : α → σ → ℝ) (hd : StochasticRows d) (x : α) :
    ∃ s, potential K rows w d ≤
      potential K rows w (Function.update d x (dirac s)) := by
  obtain ⟨s,hs⟩ := weighted_average_le_max (d x)
    (fun s => potential K rows w (Function.update d x (dirac s)))
    (hd.1 x) (hd.2 x)
  rw [potential_update_average K rows w d hd x] at hs
  exact ⟨s,hs⟩

theorem fix_set {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (S : Finset α) (d : α → σ → ℝ) (hd : StochasticRows d) :
    ∃ d', StochasticRows d' ∧ potential K rows w d ≤ potential K rows w d' ∧
      (∀ x ∈ S, ∃ s, d' x = dirac s) ∧ (∀ x ∉ S, d' x=d x) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty => exact ⟨d,hd,le_rfl,by simp,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨s,hs⟩ := coordinate_step K rows w d hd x
    let e := Function.update d x (dirac s)
    obtain ⟨d',hd',hval,hfixed,houtside⟩ := ih e (update_stochastic hd x s)
    refine ⟨d',hd',hs.trans hval,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨s,by rw [houtside y hx]; simp [e]⟩
      · exact hfixed y hy
    · intro y hy
      have hyS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
      have hyx : y ≠ x := fun h => hy (by simp [h])
      rw [houtside y hyS]
      simp [e,hyx]

theorem dirac_potential {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq σ] (K : σ → σ → σ → ℝ) (rows : ι → Triplet α)
    (w : ι → ℝ) (f : α → σ) :
    potential K rows w (fun x => dirac (f x)) = score K rows w f := by
  simp [potential,localMean,score,dirac]

theorem weighted_completion {α σ ι : Type*} [Fintype α] [Fintype σ]
    [Fintype ι] [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (p : σ → ℝ) (hp : ∀ s,0 ≤ p s) (hs : ∑ s,p s=1) :
    ∃ f : α → σ, mean p K * (∑ i,w i) ≤ score K rows w f := by
  classical
  have hd : StochasticRows (fun _ : α => p) := ⟨fun _ => hp,fun _ => hs⟩
  obtain ⟨d',hd',hval,hfixed,_⟩ := fix_set K rows w Finset.univ
    (fun _ : α => p) hd
  choose f hf using fun x => hfixed x (Finset.mem_univ x)
  have heq : d' = fun x => dirac (f x) := funext hf
  rw [heq,dirac_potential] at hval
  refine ⟨f,?_⟩
  convert hval using 1
  simp only [potential,localMean,mean,← Finset.sum_mul]
  ring

theorem even_weighted_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (h : ℕ) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ f : α → EvenSlot h,
      evenRatio h * (∑ i,w i) ≤ score evenKernel rows w f := by
  have hp := optimal_even_stochastic h
  obtain ⟨f,hf⟩ := weighted_completion evenKernel rows w (optimalEvenMass h)
    hp.1 hp.2
  rw [optimal_even_moment] at hf
  exact ⟨f,hf⟩

theorem odd_weighted_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ f : α → Fin k, oddRatio k * (∑ i,w i) ≤
      score (fun a b c : Fin k => baseKernel a.val b.val c.val) rows w f := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hs : (∑ _ : Fin k,(1 : ℝ)/k)=1 := by
    simp [hk.ne']
  obtain ⟨f,hf⟩ := weighted_completion
    (fun a b c : Fin k => baseKernel a.val b.val c.val) rows w
    (fun _ => (1 : ℝ)/k) (fun _ => by positivity) hs
  rw [odd_moment hk] at hf
  exact ⟨f,hf⟩

open scoped BigOperators

theorem base_budget {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : (baseClusters k f).card ≤ k+(k-1) := by
  unfold baseClusters
  calc
    _ ≤ ((Finset.range k).image (bucket f)).card +
        ((Finset.range (k-1)).image (suffix f)).card := Finset.card_union_le _ _
    _ ≤ (Finset.range k).card+(Finset.range (k-1)).card :=
      Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = _ := by simp

theorem bucket_laminar {α : Type*} [Fintype α]
    (f : α → ℕ) (i j : ℕ) :
    bucket f i ⊆ bucket f j ∨ bucket f j ⊆ bucket f i ∨
      Disjoint (bucket f i) (bucket f j) := by
  by_cases h : i=j
  · subst j; exact Or.inl (Finset.Subset.refl _)
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
    exact h (hx.symm.trans hy)

theorem bucket_suffix_laminar {α : Type*} [Fintype α]
    (f : α → ℕ) (i j : ℕ) :
    bucket f i ⊆ suffix f j ∨ Disjoint (bucket f i) (suffix f j) := by
  by_cases h : j ≤ i
  · left
    intro x hx
    have heq : f x=i := by simpa [bucket] using hx
    simpa [suffix,heq] using h
  · right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [bucket,suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
    exact h (hx ▸ hy)

theorem suffix_laminar {α : Type*} [Fintype α]
    (f : α → ℕ) (i j : ℕ) :
    suffix f i ⊆ suffix f j ∨ suffix f j ⊆ suffix f i := by
  rcases le_total i j with h | h
  · right; intro x hx
    simp only [suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact h.trans hx
  · left; intro x hx
    simp only [suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact h.trans hx

theorem base_laminar {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : Laminar (baseClusters k f) := by
  intro A hA B hB
  simp only [baseClusters,Finset.mem_union,Finset.mem_image] at hA hB
  rcases hA with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;>
    rcases hB with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩
  · exact bucket_laminar f i j
  · rcases bucket_suffix_laminar f i j with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases bucket_suffix_laminar f j i with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)
  · rcases suffix_laminar f i j with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem base_display_iff {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) (hf : ∀ x,f x<k) (r : Triplet α) :
    clusterDisplays (baseClusters k f) r ↔
      baseDisplays (f r.left) (f r.right) (f r.out) := by
  constructor
  · rintro ⟨C,hC,hl,hr,ho⟩
    simp only [baseClusters,Finset.mem_union,Finset.mem_image] at hC
    rcases hC with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and] at hl hr ho
      exact Or.inl ⟨hl.trans hr.symm,by omega⟩
    · simp only [suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hl hr ho
      unfold baseDisplays
      by_cases h : f r.left=f r.right
      · exact Or.inl ⟨h,by omega⟩
      · exact Or.inr ⟨h,by omega,by omega⟩
  · rintro (⟨heq,hne⟩ | ⟨hne,hl,hr⟩)
    · refine ⟨bucket f (f r.left),?_,?_,?_,?_⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨f r.left,Finset.mem_range.mpr (hf _),rfl⟩
      · simp [bucket]
      · simp [bucket,heq]
      · simp [bucket,hne.symm]
    · refine ⟨suffix f (f r.out+1),?_,?_,?_,?_⟩
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨f r.out+1,Finset.mem_range.mpr ?_,rfl⟩
        have hfl := hf r.left
        have hfr := hf r.right
        omega
      · simp [suffix]; omega
      · simp [suffix]; omega
      · simp [suffix]

theorem base_full {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (hk : 0<k) (f : α → ℕ) (hf : ∀ x,f x<k) :
    Finset.univ ∈ baseClusters k f := by
  by_cases h1 : k=1
  · have hb : bucket f 0=Finset.univ := by
      ext x
      have hx := hf x
      simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      omega
    rw [← hb]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0,by simp [h1],rfl⟩
  · have hs : suffix f 0=Finset.univ := by ext x; simp [suffix]
    rw [← hs]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨0,by simp; omega,rfl⟩

theorem even_budget {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) : (evenClusters f).card ≤ 2*h+2 := by
  have hb := base_budget (h+1) (macroIndex ∘ f)
  unfold evenClusters
  have hi := Finset.card_insert_le (Finset.univ.filter
    (fun x => f x=Sum.inr true)) (baseClusters (h+1) (macroIndex ∘ f))
  omega

theorem even_laminar {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) : Laminar (evenClusters f) := by
  let C := Finset.univ.filter (fun x => f x=Sum.inr true)
  have core := base_laminar (h+1) (macroIndex ∘ f)
  have hc (A) (hA : A ∈ baseClusters (h+1) (macroIndex ∘ f)) :
      C ⊆ A ∨ Disjoint C A := by
    simp only [baseClusters,Finset.mem_union,Finset.mem_image] at hA
    rcases hA with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · by_cases heq : i=h
      · left
        intro x hx
        simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx
        simp [bucket,Function.comp_apply,hx,macroIndex,heq]
      · right
        apply Finset.disjoint_left.mpr
        intro x hx hy
        simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx
        change x ∈ Finset.univ.filter (fun z => macroIndex (f z) = i) at hy
        have he := (Finset.mem_filter.mp hy).2
        rw [hx] at he
        exact heq he.symm
    · left
      intro x hx
      have hi' : i<h := by simpa using hi
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      change x ∈ Finset.univ.filter (fun z => i ≤ macroIndex (f z))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx]; exact hi'.le⟩
  intro A hA B hB
  change A ∈ insert C _ at hA
  change B ∈ insert C _ at hB
  rcases Finset.mem_insert.mp hA with rfl | hA <;>
    rcases Finset.mem_insert.mp hB with rfl | hB
  · exact Or.inl (Finset.Subset.refl _)
  · rcases hc B hB with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inr hh)
  · rcases hc A hA with hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh.symm)
  · exact core A hA B hB

theorem macro_lt {h : ℕ} (s : EvenSlot h) : macroIndex s<h+1 := by
  rcases s with i | b
  · exact i.isLt.trans (Nat.lt_succ_self _)
  · simp [macroIndex]

theorem even_display_iff {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) (r : Triplet α) :
    clusterDisplays (evenClusters f) r ↔
      evenKernel (f r.left) (f r.right) (f r.out)=1 := by
  classical
  have hb := base_display_iff (h+1) (macroIndex ∘ f) (fun x => macro_lt (f x)) r
  have hset : clusterDisplays (evenClusters f) r ↔
      clusterDisplays (baseClusters (h+1) (macroIndex ∘ f)) r ∨
      (f r.left=Sum.inr true ∧ f r.right=Sum.inr true ∧ f r.out≠Sum.inr true) := by
    simp only [clusterDisplays,evenClusters,Finset.mem_insert]
    constructor
    · rintro ⟨C,hC,hl,hr,ho⟩
      rcases hC with rfl | hC
      · right; simpa using And.intro hl (And.intro hr ho)
      · exact Or.inl ⟨C,hC,hl,hr,ho⟩
    · rintro (⟨C,hC,hl,hr,ho⟩ | ⟨hl,hr,ho⟩)
      · exact ⟨C,Or.inr hC,hl,hr,ho⟩
      · exact ⟨_,Or.inl rfl,by simpa using hl,by simpa using hr,by simpa using ho⟩
  rw [hset,hb]
  rcases hL : f r.left with i | a <;>
    rcases hR : f r.right with j | b <;>
    rcases hO : f r.out with k | c
  all_goals simp only [Function.comp_apply,hL,hR,hO,macroIndex,evenKernel,baseKernel]
  all_goals try { cases a }
  all_goals try { cases b }
  all_goals try { cases c }
  all_goals simp only [macroIndex,Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inr.injEq,
    reduceCtorEq,not_false_eq_true,and_true,true_and,
    and_false,false_and,if_true,if_false,zero_add,add_zero]
  all_goals try have hi := i.isLt
  all_goals try have hj := j.isLt
  all_goals try have hk := k.isLt
  all_goals unfold baseDisplays
  all_goals split_ifs <;> simp_all <;> try omega
  have display_eq_one (p : Prop) [Decidable p] : p ↔ (if p then (1 : ℝ) else 0) = 1 := by
    by_cases hp : p <;> simp [hp]
  exact display_eq_one (baseDisplays (macroIndex (Sum.inl i : EvenSlot h))
    (macroIndex (Sum.inl j : EvenSlot h)) (macroIndex (Sum.inr c : EvenSlot h)))

theorem even_kernel_binary {h : ℕ} (a b c : EvenSlot h) :
    evenKernel a b c=0 ∨ evenKernel a b c=1 := by
  by_cases hb : a=Sum.inr true ∧ b=Sum.inr true ∧ c=Sum.inr false
  · rcases hb with ⟨rfl,rfl,rfl⟩
    right
    simp [evenKernel,baseKernel,baseDisplays,macroIndex]
  · simp only [evenKernel,if_neg hb,add_zero]
    unfold baseKernel
    split_ifs <;> simp

theorem even_hierarchy_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (h : ℕ) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ H : Finset (Finset α), Finset.univ ∈ H ∧ Laminar H ∧ H.card ≤ 2*h+2 ∧
      evenRatio h*(∑ i,w i) ≤ clusterScore H rows w := by
  classical
  obtain ⟨f,hf⟩ := even_weighted_guarantee h rows w
  have hfull : Finset.univ ∈ evenClusters f := by
    exact Finset.mem_insert_of_mem (base_full (h+1) (by omega) (macroIndex ∘ f)
      (fun x => macro_lt (f x)))
  refine ⟨evenClusters f,hfull,even_laminar f,even_budget f,?_⟩
  convert hf using 1
  unfold clusterScore score
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hiff := even_display_iff f (rows i)
  rcases even_kernel_binary (f (rows i).left) (f (rows i).right)
      (f (rows i).out) with hzero | hone
  · have hnot : ¬clusterDisplays (evenClusters f) (rows i) := by
      intro hh
      have := hiff.mp hh
      linarith
    simp [hnot,hzero]
  · have hyes := hiff.mpr hone
    simp [hyes,hone]

theorem odd_hierarchy_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (k : ℕ) (hk : 0<k) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ H : Finset (Finset α), Finset.univ ∈ H ∧ Laminar H ∧ H.card ≤ 2*k-1 ∧
      oddRatio k*(∑ i,w i) ≤ clusterScore H rows w := by
  classical
  obtain ⟨f,hf⟩ := odd_weighted_guarantee k hk rows w
  let g := fun x => (f x).val
  have hg : ∀ x,g x<k := fun x => (f x).isLt
  refine ⟨baseClusters k g,base_full k hk g hg,base_laminar k g,?_,?_⟩
  · have hb := base_budget k g
    omega
  · convert hf using 1
    unfold clusterScore score
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [base_display_iff k g hg]
    dsimp only [g]
    unfold baseKernel
    split_ifs <;> rfl

end WeightedSmallChallenge
