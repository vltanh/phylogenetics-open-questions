module

public import ColorQuotas.Defs

@[expose] public noncomputable section
namespace ColorQuotas

private theorem div_delta {m : ℕ} (hm : 0 < m) (p n : ℕ) :
    (p + n) / m - p / m = n / m ∨ (p + n) / m - p / m = (n + m - 1) / m := by
  rw [Nat.add_div hm]
  by_cases h : m ≤ p % m + n % m
  · right
    have hp := Nat.mod_lt p hm
    have hsub : m - 1 < m := by omega
    have hceil : (n + m - 1) / m = n / m + 1 := by
      rw [show n + m - 1 = n + (m - 1) by omega, Nat.add_div hm,
        Nat.div_eq_of_lt hsub, Nat.mod_eq_of_lt hsub]
      simp [show m ≤ n % m + (m - 1) by omega]
    simp [h, hceil, Nat.add_assoc]
  · left
    simp [h]

-- BEGIN RESIDUE TARGET
/-- Each residue receives either the floor or the ceiling of the average interval count. -/
theorem residue_rounding {m : ℕ} (s : Fin m) (p n : ℕ) :
    residue (p + n) m s.val - residue p m s.val = n / m ∨
    residue (p + n) m s.val - residue p m s.val = (n + m - 1) / m := by
-- END RESIDUE TARGET
  have hs := s.isLt
  unfold residue
  rw [show p + n + m - 1 - s.val = p + (m - 1 - s.val) + n by omega,
    show p + m - 1 - s.val = p + (m - 1 - s.val) by omega]
  exact div_delta (by omega) _ _


private theorem prefix_add_interval {d : ℕ} (v : Fin d → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixTotal v a + interval v (Equiv.refl _) a b = prefixTotal v b := by
  unfold prefixTotal interval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hia : i.val < a
  · simp [hia, show i.val < b by omega, show ¬a ≤ i.val by omega]
  · simp [hia, show a ≤ i.val by omega]

private theorem prefix_succ {d : ℕ} (v : Fin d → ℕ) (k : ℕ) (hk : k < d) :
    prefixTotal v (k+1) = prefixTotal v k + v ⟨k,hk⟩ := by
  have hs : (∑ i : Fin d, if i = ⟨k,hk⟩ then v i else 0) = v ⟨k,hk⟩ := by simp
  unfold prefixTotal
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = ⟨k,hk⟩
  · simp [h]
  · have hne : i.val ≠ k := fun he => h (Fin.ext he)
    by_cases hi : i.val < k
    · simp [h, hi, show i.val < k + 1 by omega]
    · simp [h, hi, show ¬i.val < k + 1 by omega]

private theorem prefix_row {d m : ℕ} (v : Fin d → ℕ) (s : Fin m) (k : ℕ) (hk : k ≤ d) :
    prefixTotal (row v m s) k = residue (prefixTotal v k) m s.val := by
  induction k with
  | zero =>
    have hs := s.isLt
    simp [prefixTotal, residue, Nat.div_eq_of_lt (show m - 1 - s.val < m by omega)]
  | succ k ih =>
    have hkd : k < d := by omega
    rw [prefix_succ _ k hkd, ih (by omega)]
    change residue (prefixTotal v k) m s.val +
      (residue (prefixTotal v (k+1)) m s.val - residue (prefixTotal v k) m s.val) =
      residue (prefixTotal v (k+1)) m s.val
    rw [prefix_succ v k hkd]
    exact Nat.add_sub_of_le (Nat.div_le_div_right (by omega))

-- BEGIN INTERVAL TARGET
/-- The cyclic reconstruction rounds every interval of columns up or down in each row. -/
theorem rounded_intervals {d m : ℕ} (v : Fin d → ℕ)
    (s : Fin m) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    let n := interval v (Equiv.refl _) a b
    interval (row v m s) (Equiv.refl _) a b ∈ ({n/m, (n+m-1)/m} : Finset ℕ) := by
-- END INTERVAL TARGET
  let n := interval v (Equiv.refl _) a b
  change interval (row v m s) (Equiv.refl _) a b ∈ ({n/m, (n+m-1)/m} : Finset ℕ)
  have hp := prefix_add_interval v hab
  change prefixTotal v a + n = prefixTotal v b at hp
  have hr := prefix_add_interval (row v m s) hab
  rw [prefix_row v s a (hab.trans hbd), prefix_row v s b hbd, ← hp] at hr
  have he : interval (row v m s) (Equiv.refl _) a b =
      residue (prefixTotal v a + n) m s.val - residue (prefixTotal v a) m s.val := by omega
  rw [he]
  exact Finset.mem_insert.mpr ((residue_rounding s _ _).imp_right Finset.mem_singleton.mpr)

private theorem residue_formula {m : ℕ} (s : Fin m) (p : ℕ) :
    residue p m s.val = p / m + if s.val < p % m then 1 else 0 := by
  have hs := s.isLt
  have hm : 0 < m := by omega
  have hoff : m - 1 - s.val < m := by omega
  unfold residue
  rw [show p + m - 1 - s.val = p + (m - 1 - s.val) by omega, Nat.add_div hm,
    Nat.div_eq_of_lt hoff, Nat.mod_eq_of_lt hoff, Nat.add_zero]
  exact congrArg (fun x => p / m + x)
    (if_congr (show (m ≤ p % m + (m - 1 - s.val)) ↔ s.val < p % m by omega) rfl rfl)

private theorem sum_residue {m : ℕ} (hm : 0 < m) (p : ℕ) :
    ∑ s : Fin m, residue p m s.val = p := by
  have hmod := Nat.mod_lt p hm
  let e : Fin (p % m) ↪ Fin m := Fin.castLEEmb hmod.le
  have hfilter : (Finset.univ.filter fun s : Fin m => s.val < p % m) =
      (Finset.univ : Finset (Fin (p % m))).map e := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hs
      exact ⟨⟨s.val, hs⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  simp only [residue_formula, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_boole, hfilter, Finset.card_map, Nat.cast_id]
  exact Nat.div_add_mod p m

-- BEGIN TOTALS TARGET
/-- Cyclic reconstruction distributes the exact total of each column. -/
theorem row_totals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) (i : Fin d) :
    ∑ s : Fin m, row v m s i = v i := by
-- END TOTALS TARGET
  have hpoint (s : Fin m) :
      row v m s i + residue (prefixTotal v i.val) m s.val =
        residue (prefixTotal v (i.val+1)) m s.val := by
    unfold row
    apply Nat.sub_add_cancel
    apply Nat.div_le_div_right
    rw [prefix_succ v i.val i.isLt]
    omega
  have hsum := Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => hpoint s)
  rw [Finset.sum_add_distrib, sum_residue hm, sum_residue hm, prefix_succ v i.val i.isLt,
    Nat.add_comm (prefixTotal v i.val)] at hsum
  exact Nat.add_right_cancel hsum

-- BEGIN ROWS TARGET
/-- The cyclic row vector changes only at residues of nonempty prefixes. -/
theorem few_rows {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) :
    (rowKinds (m := m) v).card ≤ d + 1 := by
-- END ROWS TARGET
  classical
  let thresholds := (Finset.univ : Finset (Fin d)).image fun i => prefixTotal v (i.val + 1) % m
  let T := insert 0 thresholds
  have hT (q : ℕ) (hq : q ∈ T) : q < m := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact Nat.mod_lt _ hm
  let f (q : {x // x ∈ T}) := row v m ⟨q.val, hT q.val q.property⟩
  have hprefix (i : Fin d) : prefixTotal v i.val % m ∈ T := by
    by_cases hi : i.val = 0
    · simp [hi, T, prefixTotal]
    · have hj : i.val - 1 < d := by have := i.isLt; omega
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨⟨i.val - 1, hj⟩, Finset.mem_univ _, by
        simp only [show i.val - 1 + 1 = i.val by omega]⟩
  have hnext (i : Fin d) : prefixTotal v (i.val + 1) % m ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hsubset : rowKinds (m := m) v ⊆ T.attach.image f := by
    intro r hr
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
    let P := T.filter fun q => q ≤ s.val
    have h0 : 0 ∈ P := by simp [P, T]
    have hp : P.Nonempty := ⟨0, h0⟩
    let p := P.max' hp
    have hpP : p ∈ P := Finset.max'_mem _ _
    obtain ⟨hpT, hps⟩ := Finset.mem_filter.mp hpP
    have hlt (q : ℕ) (hq : q ∈ T) : p < q ↔ s.val < q := by
      constructor
      · intro h
        by_contra! hqs
        exact (not_lt_of_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq,hqs⟩))) h
      · exact lt_of_le_of_lt hps
    refine Finset.mem_image.mpr ⟨⟨p, hpT⟩, Finset.mem_attach _ _, ?_⟩
    funext i
    have hformula (x : ℕ) : residue x m p = x / m + if p < x % m then 1 else 0 :=
      residue_formula (s := ⟨p, hT p hpT⟩) x
    simp only [f, row, hformula, residue_formula, hlt _ (hprefix i), hlt _ (hnext i)]
  calc
    (rowKinds (m := m) v).card ≤ (T.attach.image f).card := Finset.card_le_card hsubset
    _ ≤ T.attach.card := Finset.card_image_le
    _ = T.card := Finset.card_attach
    _ ≤ thresholds.card + 1 := Finset.card_insert_le _ _
    _ ≤ d + 1 := Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1

namespace OpenGoals

def FeasibleIff : Prop :=
  ∀ {d t : ℕ} (G : Instance d t)
    (_ : ∀ i, 0 < G.supply i)
    (_ : ∀ i, (i,i) ∉ G.edges)
    (_ : ∀ j, ∀ q ∈ (G.profile j).quotas, q.start < q.stop ∧ q.stop ≤ d ∧ q.lower ≤ q.upper),
    graphColorable G ↔ aggregate G

def BipartiteSubsetSum : Prop :=
  ∀ {t : ℕ} (w : Fin t → ℕ) (a b : ℕ)
    (_ : ∀ j, 0 < w j) (_ : 0 < a) (_ : 0 < b) (_ : ∑ j, w j = a+b),
    graphColorable (twoSides w a b) ↔ ∃ S : Finset (Fin t), ∑ j ∈ S, w j = a

end OpenGoals

end ColorQuotas
