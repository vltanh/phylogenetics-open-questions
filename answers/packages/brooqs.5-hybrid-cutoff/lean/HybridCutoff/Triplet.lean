module

public import HybridCutoff.TripletDefs

@[expose] public noncomputable section

open HybridCutoff Finset
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

private lemma gap_product {x y z u a b c d η : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (ha' : |x-a| ≤ η) (hb' : |y-b| ≤ η) (hc' : |z-c| ≤ η) (hd' : |u-d| ≤ η) :
    |(x-y)*(z-u) - (a-b)*(c-d)| ≤ 4*η := by
  have h₁ : |x-y| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
  have h₂ : |c-d| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hc.1,hc.2,hd.1,hd.2])
  rw [show (x-y)*(z-u) - (a-b)*(c-d) =
      (x-y)*((z-c)-(u-d)) + ((x-a)-(y-b))*(c-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 1 * (η + η) + (η + η) * 1 :=
      add_le_add (mul_le_mul h₁ ((abs_sub _ _).trans (add_le_add hc' hd'))
        (abs_nonneg _) zero_le_one)
        (mul_le_mul ((abs_sub _ _).trans (add_le_add ha' hb')) h₂
          (abs_nonneg _) (by linarith [abs_nonneg (x-a)]))
    _ = _ := by ring

lemma contrast_error (X P : Triple) (η : ℝ)
    (hx : ∀ w i, X w i ∈ Set.Icc 0 1) (hp : ∀ w i, P w i ∈ Set.Icc 0 1)
    (he : ∀ w i, |X w i - P w i| ≤ η) : |contrast X - contrast P| ≤ 8*η := by
  unfold contrast
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (gap_product (hx _ _) (hx _ _) (hp _ _) (hp _ _)
    (he _ _) (he _ _) (he _ _) (he _ _))
    (gap_product (hx _ _) (hx _ _) (hp _ _) (hp _ _)
      (he _ _) (he _ _) (he _ _) (he _ _))).trans_eq (by ring)

lemma orientation (R : Routes) (ha : 0 < R.a) (hb : 0 < R.b)
    (h1 : R.moments false 0 < R.moments false 1)
    (h2 : R.moments false 0 < R.moments false 2) :
    (R.i = 1 ∧ R.j = 2) ∨ (R.i = 2 ∧ R.j = 1) := by
  have hs (k : Fin 3) (hk : R.moments false 0 < R.moments false k) :
      R.i = k ∨ R.j = k := by
    by_contra! hn
    simp [Routes.moments,hn.1.symm,hn.2.symm] at hk
    split_ifs at hk <;> linarith
  have := hs 1 h1
  have := hs 2 h2
  grind

lemma contrast_routes (R : Routes) (h : (R.i = 1 ∧ R.j = 2) ∨ (R.i = 2 ∧ R.j = 1)) :
    contrast R.moments = if R.i = 1 then -(R.a * R.b * (R.v - R.u))
      else R.a * R.b * (R.v - R.u) := by
  rcases h with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Routes.moments,contrast,hi,hj] <;> ring

lemma report_correct (name : Fin 3 → Fin d) (h : Fin d) (R : Routes)
    (X : Triple) (η : ℝ) (hn : 0 ≤ η) (hg : R.geometry name h) (hm : R.margin η)
    (hx : ∀ w i, X w i ∈ Set.Icc 0 1) (hp : ∀ w i, R.moments w i ∈ Set.Icc 0 1)
    (he : ∀ w i, |X w i - R.moments w i| ≤ η)
    (h1 : X false 0 + 2*η < X false 1) (h2 : X false 0 + 2*η < X false 2) :
    report name X η = some h := by
  have ht := fun i => abs_le.mp (he false i)
  have ho := orientation R hg.1 hg.2.1 (by linarith [(ht 0).1,(ht 1).2])
    (by linarith [(ht 0).1,(ht 2).2])
  have hne : R.i ≠ R.j := by grind
  have he' := abs_le.mp (contrast_error X R.moments η hx hp he)
  rw [contrast_routes R ho] at he'
  unfold report
  rw [ite_eq_left ⟨h1,h2⟩]
  rcases hg.2.2.resolve_left hne with ⟨htie,hzero⟩|⟨hlt,hgoal⟩
  · have eq := hzero 0 (by grind) (by grind)
    simp only [htie,sub_self,mul_zero,neg_zero,ite_self,sub_zero] at he'
    rw [ite_eq_right (not_lt.mpr he'.2),ite_eq_right (not_lt.mpr he'.1),eq]
  have hgap := hm hne hlt
  rcases ho with ⟨hi,hj⟩|⟨hi,hj⟩
  · simp [hi] at he'
    rw [ite_eq_right (by linarith),ite_eq_left (by linarith),← hj,hgoal]
  simp [hi] at he'
  rw [ite_eq_left (by linarith),← hj,hgoal]

lemma witness_pass (R : Routes) (X : Triple) (η : ℝ) (hw : R.witness η)
    (he : ∀ w i, |X w i - R.moments w i| ≤ η) :
    X false 0 + 2*η < X false 1 ∧ X false 0 + 2*η < X false 2 := by
  have ho : (R.i = 1 ∧ R.j = 2) ∨ (R.i = 2 ∧ R.j = 1) := by
    obtain ⟨hi,hj,hk,_⟩ := hw
    omega
  have h0 := (abs_le.mp (he false 0)).2
  have h1 := (abs_le.mp (he false 1)).1
  have h2 := (abs_le.mp (he false 2)).1
  obtain ⟨_,_,_,ha,hb⟩ := hw
  rcases ho with ⟨hi,hj⟩|⟨hi,hj⟩ <;>
    simp [Routes.moments,hi,hj] at h0 h1 h2 <;> constructor <;> linarith

/-- `thm:triplet` Hybrid recovery from separated contrasts. -/
lemma triplet_recovery {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (h : Fin d)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).geometry (names j) h) (hm : ∀ j, (R j).margin η)
    (hw : ∃ j, (R j).witness η)
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η) :
    reports names X η = {h} := by
  have correct := fun j => report_correct (names j) h (R j) (X j) η hn
    (hg j) (hm j) (hx j) (hp j) (he j)
  ext x
  constructor
  · rintro ⟨j,hj⟩
    by_cases ht : X j false 0 + 2*η < X j false 1 ∧ X j false 0 + 2*η < X j false 2
    · exact Option.some.inj (hj.symm.trans (correct j ht.1 ht.2))
    simp [report,ht] at hj
  intro heq
  obtain ⟨j,hj⟩ := hw
  have ht := witness_pass _ _ _ hj (he j)
  rw [Set.mem_singleton_iff] at heq
  exact ⟨j,heq.symm ▸ correct j ht.1 ht.2⟩

end HybridCutoffProof
