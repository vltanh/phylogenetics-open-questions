import Distique.Anchors
namespace Distique
open Finset
noncomputable section

lemma sum_pulse {m a : ℕ} (ha : a < 2*m) : ∑ z ∈ taxa m, pulse a z = 1 := by
  simp [taxa, pulse, ha]

lemma base_symm (m : ℕ) (t g : ℝ) (a b : ℕ) : base m t g a b = base m t g b a := by
  have h : pulse a b = pulse b a := by simp [pulse, eq_comm]
  unfold base
  rw [h]
  ring

lemma base_diag {m : ℕ} (hm : 4 ≤ m) (t g : ℝ) (a : ℕ) : base m t g a a = 0 := by
  simp only [base, pulse, cherry, mates, ordinary]
  split_ifs <;> simp_all <;> try omega <;> ring

/-- Literal row sums of the actual derived block matrix. -/
theorem base_row {m a : ℕ} (hm : 4 ≤ m) (ha : a < 2*m) (t g : ℝ) :
    (∑ z ∈ taxa m, base m t g a z) = rowBase m t g a := by
  have h0 := sum_pulse (show 0 < 2*m by omega)
  have h1 := sum_pulse (show 1 < 2*m by omega)
  have hy := sum_pulse (show 2*m-2 < 2*m by omega)
  have hY := sum_pulse (show 2*m-1 < 2*m by omega)
  have hdiag := sum_pulse ha
  simp only [base, cherry, ordinary, mates, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul]
  simp only [h0, h1, hy, hY, hdiag]
  simp only [sum_const, taxa, card_range, nsmul_eq_mul]
  simp only [rowBase, cherry, mates, ordinary]
  push_cast
  ring

lemma coeffs {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 ≤ t) :
    (2*m-2 : ℝ)*(t/(m-1 : ℝ))=2*t ∧
    (2*m-4 : ℝ)*(t/(m-2 : ℝ))=2*t ∧
    0 ≤ t/(m-1 : ℝ) ∧ 0 ≤ t/(m-2 : ℝ) ∧ t/(m-2 : ℝ) ≤ t/2 := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ)-1 > 0 := by linarith
  have h2 : (m : ℝ)-2 > 0 := by linarith
  refine ⟨?_, ?_, div_nonneg ht h1.le, div_nonneg ht h2.le, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring
  · apply (div_le_iff₀ h2).2
    nlinarith

/-- The first NJ minimizer is the intended cherry, with a uniform positive margin. -/
theorem first_base_gap {m a b : ℕ} {t g : ℝ} (hm : 4 ≤ m) (ht : 0 ≤ t)
    (hg : 0 ≤ g) (ha : a < 2*m) (hb : b < 2*m) (hab : a < b)
    (hne : (a,b) ≠ (0,1)) :
    nj (taxa m) (base m t g) 0 1 + 2*t ≤ nj (taxa m) (base m t g) a b := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef := coeffs hm ht
  have hg3 : 0 ≤ (2*m-3 : ℝ)*g := mul_nonneg (by linarith) hg
  have hg4 : 0 ≤ (2*m-4 : ℝ)*g := mul_nonneg (by linarith) hg
  simp only [nj, base_row hm (show 0 < 2*m by omega), base_row hm (show 1 < 2*m by omega),
    base_row hm ha, base_row hm hb]
  simp only [taxa, card_range]
  push_cast
  simp only [base, rowBase, pulse, cherry, mates, ordinary]
  have habne : a ≠ b := Nat.ne_of_lt hab
  have hy0 : 2*m-2 ≠ 0 := by omega
  have hy1 : 2*m-2 ≠ 1 := by omega
  have hY0 : 2*m-1 ≠ 0 := by omega
  have hY1 : 2*m-1 ≠ 1 := by omega
  have hyY : 2*m-2 ≠ 2*m-1 := by omega
  rcases hcoef with ⟨hL, hH, hL0, hH0, hH2⟩
  rcases special_label m a with (rfl | rfl | rfl | rfl | ⟨ha0,ha1,hay,haY⟩) <;>
    rcases special_label m b with (rfl | rfl | rfl | rfl | ⟨hb0,hb1,hby,hbY⟩)
  all_goals first | contradiction | omega | skip
  all_goals
    try have ha0' := Ne.symm ha0
    try have ha1' := Ne.symm ha1
    try have hay' := Ne.symm hay
    try have haY' := Ne.symm haY
    try have hb0' := Ne.symm hb0
    try have hb1' := Ne.symm hb1
    try have hby' := Ne.symm hby
    try have hbY' := Ne.symm hbY
    simp [hy0, hy1, hY0, hY1, hyY, Ne.symm hy0, Ne.symm hy1, Ne.symm hY0, Ne.symm hY1, Ne.symm hyY, *]
    nlinarith only [ht, hmR, hL, hH, hL0, hH0, hH2, hg3, hg4]

lemma joined_mem {m a : ℕ} (hm : 4 ≤ m) :
    a ∈ joinedTaxa m ↔ a=2*m ∨ (a<2*m ∧ a≠0 ∧ a≠1) := by
  simp only [joinedTaxa, taxa, mem_insert, mem_erase, mem_range]
  tauto

lemma joined_card {m : ℕ} (hm : 4 ≤ m) : (joinedTaxa m).card = 2*m-1 := by
  have h0 : 0 ∈ taxa m := by simp [taxa]; omega
  have h1 : 1 ∈ (taxa m).erase 0 := by simp [taxa]; omega
  have hn : 2*m ∉ ((taxa m).erase 0).erase 1 := by simp [taxa]
  rw [joinedTaxa, card_insert_of_notMem hn, card_erase_of_mem h1,
    card_erase_of_mem h0]
  simp [taxa]
  omega

lemma sum_rest {m : ℕ} (hm : 4 ≤ m) (F : ℕ → ℝ) :
    (∑ z ∈ ((taxa m).erase 0).erase 1, F z) = (∑ z ∈ taxa m, F z)-F 0-F 1 := by
  have h0 : 0 ∈ taxa m := by simp [taxa]; omega
  have h1 : 1 ∈ (taxa m).erase 0 := by simp [taxa]; omega
  rw [sum_erase_eq_sub h1, sum_erase_eq_sub h0]

lemma joined_entry {m a : ℕ} {t g : ℝ} (hm : 4 ≤ m) (ha : a < 2*m)
    (ha0 : a≠0) (ha1 : a≠1) :
    join m (base m t g) (2*m) a = short m t g +
      if a=2*m-2 ∨ a=2*m-1 then 0 else delta m t := by
  have hn : a ≠ 2*m := by omega
  have hn' := Ne.symm hn
  have hy0 : 2*m-2 ≠ 0 := by omega
  have hy1 : 2*m-2 ≠ 1 := by omega
  have hY0 : 2*m-1 ≠ 0 := by omega
  have hY1 : 2*m-1 ≠ 1 := by omega
  have hyY : 2*m-2 ≠ 2*m-1 := by omega
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ)-1 ≠ 0 := by linarith
  rcases special_label m a with (rfl | rfl | rfl | rfl | ⟨_,_,hay,haY⟩)
  all_goals try contradiction
  all_goals
    try have hay' := Ne.symm hay
    try have haY' := Ne.symm haY
    simp [join, base, short, delta, pulse, cherry, mates, ordinary,
      hy0, hy1, hY0, hY1, hyY, Ne.symm hy0, Ne.symm hy1, Ne.symm hY0, Ne.symm hY1, Ne.symm hyY,
      Ne.symm ha0, Ne.symm ha1, *] <;> field_simp [hm1] <;> ring

lemma joined_old_entry {m a b : ℕ} (hm : 4 ≤ m) (t g : ℝ)
    (ha : a<2*m) (hb : b<2*m) (ha0 : a≠0) (ha1 : a≠1) (hb0 : b≠0) (hb1 : b≠1) :
    join m (base m t g) a b = if a=b then 0 else beta := by
  have hna : a ≠ 2*m := by omega
  have hnb : b ≠ 2*m := by omega
  simp only [join, base, pulse, cherry, mates, ordinary]
  split_ifs <;> simp_all <;> ring

lemma join_symm (m : ℕ) (D : ℕ → ℕ → ℝ) (hsym : ∀ a b, D a b=D b a) (a b : ℕ) :
    join m D a b = join m D b a := by
  unfold join
  split_ifs <;> simp_all [eq_comm]

/-- Row sums after the first contraction, derived using finite-sum erasure. -/
theorem joined_row {m a : ℕ} {t g : ℝ} (hm : 4 ≤ m) (ha : a ∈ joinedTaxa m) :
    (∑ z ∈ joinedTaxa m, join m (base m t g) a z) =
      if a=2*m then (2*m-2 : ℝ)*short m t g+(2*m-4 : ℝ)*delta m t
      else (2*m-3 : ℝ)*beta+short m t g+
        if a=2*m-2 ∨ a=2*m-1 then 0 else delta m t := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 2*m ∉ ((taxa m).erase 0).erase 1 := by simp [taxa]
  have h0 : 0 < 2*m := by omega
  have h1 : 1 < 2*m := by omega
  have hrest : (((taxa m).erase 0).erase 1).card = 2*m-2 := by
    have h0mem : 0 ∈ taxa m := by simp [taxa]; omega
    have h1mem : 1 ∈ (taxa m).erase 0 := by simp [taxa]; omega
    rw [card_erase_of_mem h1mem, card_erase_of_mem h0mem]
    simp [taxa]; omega
  have hy0 : 2*m-2 ≠ 0 := by omega
  have hy1 : 2*m-2 ≠ 1 := by omega
  have hY0 : 2*m-1 ≠ 0 := by omega
  have hY1 : 2*m-1 ≠ 1 := by omega
  have hyY : 2*m-2 ≠ 2*m-1 := by omega
  have hm1 : (m : ℝ)-1 ≠ 0 := by linarith
  have hm2 : (m : ℝ)-2 ≠ 0 := by linarith
  rw [joinedTaxa, sum_insert hn]
  by_cases han : a=2*m
  · subst a
    have heq : (∑ z ∈ ((taxa m).erase 0).erase 1, join m (base m t g) (2*m) z) =
        ((∑ z ∈ ((taxa m).erase 0).erase 1, base m t g 0 z) +
          (∑ z ∈ ((taxa m).erase 0).erase 1, base m t g 1 z) -
          (2*m-2 : ℝ)*base m t g 0 1)/2 := by
      have hp : ∀ z ∈ ((taxa m).erase 0).erase 1,
          join m (base m t g) (2*m) z = (base m t g 0 z+base m t g 1 z-base m t g 0 1)/2 := by
        intro z hz
        have hz' : z < 2*m := by simp only [mem_erase, taxa, mem_range] at hz; tauto
        simp [join, show 2*m≠z by omega]
      rw [sum_congr rfl hp, ← sum_div, sum_sub_distrib, sum_add_distrib]
      simp only [sum_const, hrest, nsmul_eq_mul, Nat.cast_sub (show 2 ≤ 2*m by omega)]
      push_cast
      rfl
    rw [heq, sum_rest hm, sum_rest hm, base_row hm h0, base_row hm h1]
    simp [join, base_diag hm, rowBase, short, delta, base, pulse, cherry, mates, ordinary,
      hy0, hy1, hY0, hY1, hyY] <;> field_simp [hm1, hm2] <;> ring
  · rcases (joined_mem hm).mp ha with he | ⟨ha', ha0, ha1⟩
    · exact (han he).elim
    have heq : (∑ z ∈ ((taxa m).erase 0).erase 1, join m (base m t g) a z) =
        (∑ z ∈ ((taxa m).erase 0).erase 1, base m t g a z) := by
      apply sum_congr rfl
      intro z hz
      have hz' : z < 2*m := by simp only [mem_erase, taxa, mem_range] at hz; tauto
      by_cases haz : a=z
      · subst z; simp [join, base_diag hm]
      · simp [join, haz, han, show z≠2*m by omega]
    rw [heq, sum_rest hm, base_row hm ha', join_symm _ _ (base_symm _ _ _),
      joined_entry hm ha' ha0 ha1]
    simp only [if_neg han]
    rcases special_label m a with (rfl | rfl | rfl | rfl | ⟨_,_,hay,haY⟩)
    all_goals try contradiction
    all_goals
      try have hay' := Ne.symm hay
      try have haY' := Ne.symm haY
      simp [rowBase, short, delta, base, pulse, cherry, mates, ordinary,
        hy0, hy1, hY0, hY1, hyY, Ne.symm hy0, Ne.symm hy1, Ne.symm hY0, Ne.symm hY1, Ne.symm hyY,
        Ne.symm ha0, Ne.symm ha1, *] <;> field_simp [hm1, hm2] <;> ring

/-- The post-contraction margin is bounded uniformly in the number of anchors. -/
theorem gamma_bound {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 ≤ t) :
    0 ≤ delta m t ∧ (2/3 : ℝ)*t ≤ gamma m t := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < m-1 := by linarith
  have h2 : (0 : ℝ) < m-2 := by linarith
  have hd : delta m t = (m : ℝ)*t/(2*((m : ℝ)-1)*((m : ℝ)-2)) := by
    unfold delta; field_simp; ring
  have hg : gamma m t = (m : ℝ)*((m : ℝ)-3)*t/(((m : ℝ)-1)*((m : ℝ)-2)) := by
    unfold gamma; rw [hd]; field_simp; ring
  constructor
  · rw [hd]; positivity
  · rw [hg]
    apply (le_div_iff₀ (mul_pos h1 h2)).2
    have : 0 ≤ ((m : ℝ)-4)*((m : ℝ)+1)*t := by positivity
    nlinarith

/-- Every second minimizer is one of the two wrong cluster-mate pairs. -/
theorem second_base_gap {m a b : ℕ} {t g : ℝ} (hm : 4 ≤ m) (ht : 0 ≤ t)
    (ha : a ∈ joinedTaxa m) (hb : b ∈ joinedTaxa m) (hab : a<b)
    (hwrong : ¬wrongSecond m a b) :
    nj (joinedTaxa m) (join m (base m t g)) (2*m) (2*m-2)+gamma m t ≤
      nj (joinedTaxa m) (join m (base m t g)) a b := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hd := (gamma_bound hm ht).1
  have hnmem : 2*m ∈ joinedTaxa m := by simp [joinedTaxa]
  have hymem : 2*m-2 ∈ joinedTaxa m := by rw [joined_mem hm]; right; omega
  have ha' := (joined_mem hm).mp ha
  have hb' := (joined_mem hm).mp hb
  have han : a ≠ 2*m := by omega
  obtain ⟨ham, ha0, ha1⟩ := ha'.resolve_left han
  have hy : 2*m-2 ≠ 2*m := by omega
  have hry := joined_entry (t := t) (g := g) hm
    (show 2*m-2 < 2*m by omega) (by omega) (by omega)
  simp only [nj, joined_row hm hnmem, joined_row hm hymem, joined_row hm ha,
    joined_row hm hb, joined_card hm, hry, if_pos rfl, if_neg han, if_neg hy,
    true_or, add_zero]
  have hcast : ((2*m-1 : ℕ) : ℝ) = (2*m-1 : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    push_cast; ring
  rw [hcast]
  by_cases hbn : b = 2*m
  · subst b
    have hna : ¬ (a = 2*m-2 ∨ a = 2*m-1) := by
      intro h
      exact hwrong (Or.inr ⟨rfl, h⟩)
    rw [join_symm _ _ (base_symm _ _ _), joined_entry hm ham ha0 ha1]
    simp [hna]
    unfold gamma
    ring_nf <;> linarith
  · obtain ⟨hbm, hb0, hb1⟩ := hb'.resolve_left hbn
    rw [joined_old_entry hm t g ham hbm ha0 ha1 hb0 hb1]
    simp only [if_neg hbn, if_neg (Nat.ne_of_lt hab)]
    unfold gamma
    split_ifs <;> linarith

end
end Distique
