module
public import QuartetBayes.QuartetCover
import all QuartetBayes.Defs
public section

namespace QuartetBayes
open scoped BigOperators

/-- A binary tree induces one resolved quartet on each four-set. -/
theorem binaryCount {n : ℕ} (hn : 4 ≤ n) (a : Fin n) (S : Sides n)
    (hS : Binary a S) : (qs S).card = n.choose 4 := by
  classical
  have mem_display {q} : q ∈ qs S ↔ Displays S q := by simp [qs]
  calc
    (qs S).card = ((Finset.univ : Finset (Fin n)).powersetCard 4).card := by
      refine Finset.card_bij (fun q _ => quartetSupport q) ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,(displayed_support S q (mem_display.mp hq)).1⟩
      · intro q hq r hr hSupport
        exact displayed_support_injective hS.2.2 (mem_display.mp hq) (mem_display.mp hr) hSupport
      · intro W hW
        obtain ⟨q,hq,hSupport⟩ := quartetSupport_surjective hn a S hS W (Finset.mem_powersetCard.mp hW).2
        exact ⟨q,mem_display.mpr hq,hSupport⟩
    _ = n.choose 4 := by simp [Finset.card_powersetCard]

private theorem twoLoss_as_overlap {n : ℕ} (A B : Sides n) :
    twoLoss A B = (((qs A).card : ℝ) + ((qs B).card : ℝ)) / 2 -
      ((qs A ∩ qs B).card : ℝ) := by
  classical
  have hA : (((qs A) \ (qs B)).card : ℝ) + ((qs A ∩ qs B).card : ℝ) = ((qs A).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (qs A) (qs B)
  have hB : (((qs B) \ (qs A)).card : ℝ) + ((qs A ∩ qs B).card : ℝ) = ((qs B).card : ℝ) := by
    rw [Finset.inter_comm]
    exact_mod_cast Finset.card_sdiff_add_card_inter (qs B) (qs A)
  unfold twoLoss
  linarith

private theorem agree_as_overlap {n m : ℕ} (w : Fin m → ℝ) (P : Fin m → Sides n)
    (S : Sides n) : agree w P S = ∑ i, w i * ((qs S ∩ qs (P i)).card : ℝ) := by
  classical
  unfold agree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter (fun q => q ∈ qs (P i)) (fun _ => w i)]
  rw [Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Proposition 1 for any candidate and possibly unresolved observations. -/
theorem riskIdentity {n m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (P : Fin m → Sides n) (S : Sides n) :
    risk w P S = (((qs S).card : ℝ) + ∑ i, w i * ((qs (P i)).card : ℝ))/2 -
      agree w P S := by
  classical
  rw [risk, agree_as_overlap]
  simp_rw [twoLoss_as_overlap, mul_sub, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

/-- Exact affine conversion between the two binary optimization objectives. -/
theorem binaryIdentity {n m : ℕ} (hn : 4 ≤ n) (a : Fin n) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (P : Fin m → Sides n)
    (hP : ∀ i, Binary a (P i)) (S : Sides n) (hS : Binary a S) :
    risk w P S = (n.choose 4 : ℝ) - agree w P S := by
  rw [riskIdentity w hw hs P S, binaryCount hn a S hS]
  simp_rw [fun i => binaryCount hn a (P i) (hP i)]
  rw [← Finset.sum_mul, hs, one_mul]
  ring

/-- A four-leaf star against any resolved quartet costs half a unit. -/
theorem starOnFour (a : Fin 4) (S : Sides 4) (hS : Binary a S) :
    twoLoss ∅ S = 1/2 := by
  classical
  have hSize : S.card = 1 := hS.1
  obtain ⟨C, rfl⟩ := Finset.card_eq_one.mp hSize
  obtain ⟨_, hLower, hUpper⟩ := hS.2.1 C (Finset.mem_singleton_self _)
  have hC : C.card = 2 := by omega
  have hComplement : (Cᶜ : Finset (Fin 4)).card = 2 := by simp [Finset.card_compl, hC]
  have hStar : qs (∅ : Sides 4) = ∅ := by
    ext q
    simp [qs, Displays]
  have hQuartets : qs ({C} : Sides 4) = {({C,Cᶜ} : Quartet 4)} := by
    ext q
    simp only [qs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, rfl, hu, hv, _, D, hD, separation⟩
      have hDC : D = C := Finset.mem_singleton.mp hD
      subst D
      rcases separation with ⟨hNear,hFar⟩ | ⟨hNear,hFar⟩
      · have hU : u = C := Finset.eq_of_subset_of_card_le hNear (by omega)
        have hV : v = Cᶜ := Finset.eq_of_subset_of_card_le
          (fun x hx => by simpa using Finset.disjoint_left.mp hFar hx) (by omega)
        rw [hU,hV]
      · have hV : v = C := Finset.eq_of_subset_of_card_le hNear (by omega)
        have hU : u = Cᶜ := Finset.eq_of_subset_of_card_le
          (fun x hx => by simpa using Finset.disjoint_left.mp hFar hx) (by omega)
        rw [hU,hV,Finset.pair_comm]
    · rintro rfl
      have hDisjoint : Disjoint C Cᶜ := Finset.disjoint_left.mpr
        (fun _ hx hOutside => Finset.mem_compl.mp hOutside hx)
      exact ⟨C,Cᶜ,rfl,hC,hComplement,hDisjoint,C,Finset.mem_singleton_self _,
        Or.inl ⟨subset_refl _,hDisjoint.symm⟩⟩
  simp [twoLoss, hStar, hQuartets]

end QuartetBayes
