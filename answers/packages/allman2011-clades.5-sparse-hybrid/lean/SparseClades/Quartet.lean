module

public import SparseClades.Risk
public import SparseClades.QuartetDefs

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset Filter Topology MeasureTheory

theorem rational_schedule : Schedule cutoff := by
  have rt : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h
  have first : Tendsto (fun m : ℕ => (m.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp rt
  have k : Tendsto (fun m : ℕ => (m.sqrt.sqrt : ℝ)) atTop atTop :=
    first.comp rt
  constructor
  · filter_upwards [k.eventually (eventually_gt_atTop 0)] with m hm
    exact one_div_pos.mpr hm
  · exact tendsto_const_nhds.div_atTop k
  · apply tendsto_atTop_mono' _ _ first
    filter_upwards [k.eventually (eventually_gt_atTop 0)] with m hm
    unfold cutoff
    rw [div_pow,one_pow,← mul_div_assoc,mul_one, le_div_iff₀ (by positivity)]
    have h : (m.sqrt.sqrt:ℝ)^2 ≤ m.sqrt := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le m.sqrt
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.sqrt_le m)

theorem quartet_gap (x y : ℝ) (hx : 1/2 ≤ x) (hy : 49/50 ≤ y) (hi : y ≤ 1) :
    13/1800 ≤ cdProb x y - abcProb x y := by
  have nonneg : 0 ≤ y := by linarith
  have xy : 49/100 ≤ x*y := by
    nlinarith [mul_le_mul_of_nonneg_right hx nonneg]
  have small : x*y^3 ≤ x*y := by
    have y2 : y^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left y2 (show 0 ≤ x*y by linarith)]
  unfold cdProb abcProb
  linarith

variable {α : Type*} [DecidableEq α] {S H : Family α} {p : Table α}

theorem only_conflict (X B : Finset α) (c d : α) (hcX : c ∉ X) (hdX : d ∉ insert c X)
    (hx : Compatible X B) (ht : Compatible (insert c X) B)
    (hq : Compatible (insert d (insert c X)) B) (conf : ¬Compatible {c,d} B) :
    B = insert c X := by
  have touches : ¬Disjoint ({c,d} : Finset α) B := fun h => conf (Or.inl h)
  have outside : ¬B ⊆ ({c,d} : Finset α) := fun h => conf (Or.inr (Or.inr h))
  have misses : ¬({c,d} : Finset α) ⊆ B := fun h => conf (Or.inr (Or.inl h))
  obtain ⟨j,hj,jB⟩ := not_disjoint_iff.mp touches
  have sub : ({c,d} : Finset α) ⊆ insert d (insert c X) := by
    exact insert_subset_iff.mpr ⟨by simp, singleton_subset_iff.mpr (by simp)⟩
  have small : B ⊆ insert d (insert c X) := by
    rcases hq with h | h | h
    · exact (disjoint_left.mp h (sub hj) jB).elim
    · exact (misses (Subset.trans sub h)).elim
    exact h
  obtain ⟨i,ib,ine⟩ := not_subset.mp outside
  have ix : i ∈ X := by
    have := small ib
    simp only [mem_insert,mem_singleton] at ine this
    tauto
  have xsub : X ⊆ B := by
    rcases hx with h | h | h
    · exact (disjoint_left.mp h ix ib).elim
    · exact h
    have jb := h jB
    grind
  have hc : c ∈ B := by
    rcases ht with h | h | h
    · exact (disjoint_left.mp h (mem_insert_of_mem ix) ib).elim
    · exact h (mem_insert_self _ _)
    have := h jB
    grind
  apply Subset.antisymm
  · intro b hb
    rcases mem_insert.mp (small hb) with rfl | h
    · exact (misses (insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hb⟩)).elim
    exact h
  exact insert_subset_iff.mpr ⟨hc,xsub⟩

theorem embedded_anomaly (h : Caterpillar S H p) :
    Anomaly S H p (1/2000) ∧ zone S H p = true := by
  classical
  obtain ⟨tree,X,c,d,x,y,ne,hc,hd,hX,hT,hQ,hF,hx,hy,hi,hcd,habc⟩ := h
  have falseClade : ({c,d} : Finset α) ∉ H := by
    intro hh
    obtain ⟨a,ha⟩ := ne
    rcases tree _ hh _ hT with u | u | u
    · exact disjoint_left.mp u (mem_insert_self c _) (mem_insert_self c _)
    · exact hd (u (by simp))
    have := u (mem_insert_of_mem ha)
    grind
  have gap := quartet_gap x y hx hy hi
  have each (r : ℝ) (hr : r ≤ 1/2000) : Anomaly S H p r := by
    refine ⟨{c,d},hF,falseClade,?_⟩
    intro B hB conf
    rw [only_conflict X B c d hc hd (tree _ hX _ hB) (tree _ hT _ hB) (hQ _ hB) conf]
    linarith [(abs_le.mp hcd).1, (abs_le.mp habc).2]
  exact ⟨each _ le_rfl, decide_eq_true (each 0 (by norm_num))⟩

end SparseClades
