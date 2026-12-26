module
public import SlowSites.Defs
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

theorem thinning {P : Type} (D : Layout P) (C : Screen D) (q : P → ℝ)
    (S : Finset P) (ok : PilotOK D C q) (run : Scan D C q S) : Sparse D S := by
  have bound (x : P) (hx : x ∈ S) : D.d x ≤ D.cap := by
    by_contra! h
    have e := Real.exp_lt_exp.mpr (neg_lt_neg h)
    linarith [C.rejectLong,(run.valid x hx).2,(ok x).2]
  constructor
  · let B := fun x => D.core.filter (fun y => ∃ z ∈ D.cross x y, D.d z ≤ D.far)
    have cover : D.core ⊆ S.biUnion B := by
      intro y hy
      have top := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg (D.coreShort y hy))) C.positive.le
      obtain ⟨x,hx,z,hz,hi⟩ := run.covers y (D.coreSub hy) (by
        linarith [C.keepShort,(ok y).1])
      have dist : D.d z ≤ D.far := by
        by_contra! h
        linarith [C.keepFar,(ok z).2,exp_lt_exp.mpr (neg_lt_neg h)]
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,z,hz,dist⟩⟩
    calc
      D.core.card ≤ (S.biUnion B).card := card_le_card cover
      _ ≤ ∑ x ∈ S, (B x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, D.volume := sum_le_sum fun x hx => D.packing x (run.valid x hx).1
      _ = _ := by simp
  · exact fun x hx => ⟨D.minDist x (run.valid x hx).1,bound x hx⟩
  intro x hx y hy ne meet
  obtain ⟨z,hz,h⟩ := D.crossShort x (run.valid x hx).1 y (run.valid y hy).1
    (bound x hx) (bound y hy) meet
  have top := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) C.positive.le
  exact run.remote x hx y hy ne ⟨z,hz,by linarith [C.removeNear,(ok z).1]⟩

theorem margin {P : Type} (D : Layout P) (S : Finset P) (h : Sparse D S)
    (η r : ℝ) (pos : 0 < η) (fast : 1+η ≤ r) :
    S.card * (exp (-D.cap) * (1 - exp (-(η*D.lower)))) ≤
      profile D S 1 - profile D S r := by
  unfold profile
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨lo,hi⟩ := h.bounds x hx
  have e := mul_le_mul_of_nonneg_right fast (D.positive.le.trans lo)
  have j := mul_le_mul_of_nonneg_left lo pos.le
  have le : exp (-(r*D.d x)) ≤ exp (-D.d x) * exp (-(η*D.lower)) := by
    rw [← exp_add,exp_le_exp]
    linarith
  have z : 0 ≤ 1 - exp (-(η * D.lower)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pos.le D.positive.le)))
  have b := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hi)) z
  rw [one_mul]
  linarith

theorem classify {P I : Type} [Fintype I] (D : Layout P) (S : Finset P) (h : Sparse D S)
    (r z : I → ℝ) (η ε : ℝ) (pos : 0 < η) (sep : separated r η)
    (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (enough : 0 < S.card) (someSlow : (slow r).Nonempty)
    (ok : ∀ i, |z i - profile D S (r i)| ≤ S.card * ε) :
    selected z (2 * S.card * ε) = slow r := by
  have gap (i : I) (fast : 1+η ≤ r i) :
      4*S.card*ε < profile D S 1 - profile D S (r i) := by
    have a := mul_lt_mul_of_pos_left width (show 0 < (S.card:ℝ) by positivity)
    linarith [margin D S h η (r i) pos fast]
  have nn : 0 ≤ (S.card:ℝ)*ε := by
    obtain ⟨i,_⟩ := someSlow
    exact (abs_nonneg _).trans (ok i)
  ext i
  simp only [selected,slow,mem_filter,mem_univ,true_and]
  constructor
  · intro hi
    rcases sep i with e|f
    · exact e
    obtain ⟨j,hj⟩ := someSlow
    have e := (mem_filter.mp hj).2
    have b := (abs_le.mp (ok j)).1
    rw [e] at b
    linarith [hi j,gap i f,(abs_le.mp (ok i)).2]
  intro e j
  have l := (abs_le.mp (ok i)).1
  rw [e] at l
  have u := (abs_le.mp (ok j)).2
  rcases sep j with eq|f
  · rw [eq] at u
    linarith
  linarith [gap j f]

end SlowSites
