module
public import WindowEntropy.Overlap

/-! Equal keys in distinct rows contribute only at agreeing projections. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
variable {n m k r d T : ℕ} {G : Game n m k d} {P : Key n m k r → ℕ} {δ : ℝ}

theorem common_iff (G : Game n m k d) (i j : Fin n) (a b : Fin k) (v : Fin m) :
    common G i j a b v =
      if G.edge i v ∧ G.edge j v ∧ G.project i v a = G.project j v b then 1 else 0 := by
  by_cases h : G.edge i v <;> by_cases h' : G.edge j v <;> simp [common,vote,h,h']

theorem common_nonneg (G : Game n m k d) (i j : Fin n) (a b : Fin k) (v : Fin m) :
    0 ≤ common G i j a b v := by rw [common_iff]; split <;> simp

theorem charge_nonneg (G : Game n m k d) (i j : Row n r) (a b : Fin k) (x y : Tile k m) :
    0 ≤ charge G i j a b x y := by
  refine sum_nonneg fun v _ => ?_
  split_ifs <;> first | exact le_rfl | exact common_nonneg ..

theorem charge_sum (G : Game n m k d) (i j : Row n r) (a b : Fin k) :
    ∑ x, ∑ y, charge G i j a b x y = ∑ v, common G i.2 j.2 a b v := by
  unfold charge
  have e : ∀ x : Tile k m,
      (∑ y : Tile k m, ∑ v : Fin m, if x=((a,0),v) then
        if y=((b,0),v) then common G i.2 j.2 a b v else 0 else 0) =
        ∑ v : Fin m, if x=((a,0),v) then common G i.2 j.2 a b v else 0 := by
    intro x
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    by_cases h : x=((a,0),v) <;> simp [h]
  simp_rw [e]
  rw [sum_comm]
  simp

theorem charge_live {i j : Row n r} (ne : i ≠ j) {x y : Tile k m}
    (e : key G i x = key G j y) {s t : ℕ} {a b : Fin k}
    (da : Reads m T s a) (db : Reads m T t b) (live : ∃ u < m*T,
      Covers T x (s+u) ∧ Covers T y (t+u)) : 1 ≤ charge G i j a b x y := by
  obtain ⟨u,hu,ha,hb⟩ := live
  obtain ⟨⟨l,l'⟩,v⟩ := x
  obtain ⟨⟨q,q'⟩,w⟩ := y
  unfold key at e
  split_ifs at e with h g g <;> simp [ne] at e
  obtain ⟨rfl,eq⟩ := e
  obtain ⟨rfl,hi⟩ := h
  obtain ⟨rfl,hj⟩ := g
  obtain rfl := da v l ⟨u,hu,ha⟩
  obtain rfl := db v q ⟨u,hu,hb⟩
  simp [charge,common_iff,hi,hj,eq]

theorem pair_cap (good : GoodCode P T δ) {i j : Row n r} (ne : i ≠ j)
    {s t : ℕ} {a b : Fin k} (da : Reads m T s a) (db : Reads m T t b) (x y : Tile k m) :
    overlap T (P (key G i x)) (P (key G j y)) x y s t ≤
      T * charge G i j a b x y + δ*T := by
  have u := charge_nonneg G i j a b x y
  have h := good.2.1
  by_cases e : key G i x = key G j y
  · by_cases l : overlap T (P (key G i x)) (P (key G j y)) x y s t = 0
    · rw [l]; positivity
    have z := charge_live ne e da db (overlap_live l)
    refine le_trans (abs_le.mp (overlap_cap _ _ _ _ _ _)).2 ?_
    exact (le_mul_of_one_le_right (by positivity) z).trans (le_add_of_nonneg_right (by positivity))
  exact (abs_le.mp (overlap_small good e x y s t)).2.trans (le_add_of_nonneg_left (by positivity))

theorem dot_cap (good : GoodCode P T δ) {i j : Row n r}
    {s t : ℕ} {a b : Fin k} (da : Reads m T s a) (db : Reads m T t b) :
    dot G P T i j s t ≤ (T:ℝ) * (∑ v, common G i.2 j.2 a b v) +
      (k*2*m:ℝ)^2 * (δ*T) + if i=j then (m:ℝ)*T else 0 := by
  by_cases e : i=j
  · subst j
    have h : dot G P T i i s t ≤ (m:ℝ)*T := by
      have aux : ∀ u, |letter G P T i u| ≤ 1 := by
        intro u
        by_cases hh : u < k*2*m*T
        · exact (letter_binary G P i good.1 hh).le
        have nz : ∀ x : Tile k m, ¬Covers T x u := by
          intro x hx
          have ht := Nat.mul_le_mul_right T (index x).isLt
          rw [Nat.succ_mul] at ht
          unfold Covers beginAt at hx
          omega
        simp [letter,patch,nz]
      refine le_trans (b:=∑ _ ∈ range (m*T), (1:ℝ)) ?_ (by simp)
      refine sum_le_sum fun u _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul (aux _) (aux _) (abs_nonneg _) zero_le_one).trans (by simp)
    have hc : 0 ≤ ∑ v, common G i.2 i.2 a b v := sum_nonneg fun _ _ => common_nonneg ..
    have hd := good.2.1
    rw [ite_eq_left rfl]
    exact h.trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right e,add_zero,dot_tiles,←charge_sum G i j]
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => pair_cap good e da db x y) ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)
end WindowEntropy
