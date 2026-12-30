module

public import StarMoments.RadialDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem support_column_sum (q : Profile n) (A : Subsets n) :
    pair q (column A) = (∑ X ∈ A.powerset, phase X * q X) * phase A := by
  have hset : Finset.univ.filter (fun X => X ⊆ A) = A.powerset := by ext; simp
  rw [← hset,Finset.sum_filter,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro X _
  unfold column contains
  split <;> ring

variable {R T : Subsets n} {q : Profile n}

theorem core_sum (he : Even R.card) (hd : Disjoint R T)
    (hs : ∀ X ⊆ R ∪ T, ¬ R ⊆ X → q X = 0) :
    (∑ X ∈ (R ∪ T).powerset, phase X * q X) =
      ∑ B ∈ T.powerset, phase B * q (R ∪ B) := by
  let G := (R ∪ T).powerset.filter (fun X => R ⊆ X)
  have hgs : G ⊆ (R ∪ T).powerset := Finset.filter_subset _ _
  rw [← Finset.sum_subset hgs (fun X hx hn => by
    rw [hs X (Finset.mem_powerset.mp hx) (fun hr => hn (Finset.mem_filter.mpr ⟨hx,hr⟩)),mul_zero])]
  symm
  apply Finset.sum_bij' (fun B _ => R ∪ B) (fun X _ => X \ R)
  · intro B hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.mem_powerset.mp hB)),
      Finset.subset_union_left⟩
  · intro X hX
    have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨hx,hr⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (hu hx)).resolve_left hr
  · exact fun B hB => Finset.union_sdiff_cancel_left
      (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB) hd)
  · exact fun X hX => Finset.union_sdiff_of_subset (Finset.mem_filter.mp hX).2
  · intro B hB
    have hb := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB) hd
    simp only [phase, Finset.card_union_of_disjoint hb, pow_add, he.neg_one_pow, one_mul]

/-- `lem:averages` Weights indexed by the number of extra leaves beyond an even core satisfy odd balance. -/
theorem radial_parity {s : ℕ → ℝ} (he : Even R.card)
    (hs : ∀ t, ¬ Even t → oddBalance s t) : parityRows (radial R s) := by
  intro A hA
  rw [support_column_sum]
  suffices hv : (∑ X ∈ A.powerset, phase X * radial R s X) = 0 by rw [hv,zero_mul]
  by_cases hr : R ⊆ A
  · let T := A \ R
    have hd : Disjoint R T := Finset.disjoint_sdiff
    have ha : R ∪ T = A := Finset.union_sdiff_of_subset hr
    have ht : ¬ Even T.card := fun h =>
      hA (by rw [← ha,Finset.card_union_of_disjoint hd]; exact he.add h)
    rw [← ha,core_sum (q:=radial R s) he hd (fun X _ hx => ite_eq_right hx)]
    calc
      _ = ∑ B ∈ T.powerset, (fun i => (-1:ℝ)^i * s i) B.card := by
        apply Finset.sum_congr rfl
        intro B hB
        have hb := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB) hd
        rw [radial,ite_eq_left Finset.subset_union_left, Finset.union_sdiff_cancel_left hb]
        rfl
      _ = 0 := by
        rw [Finset.sum_powerset_apply_card (fun i => (-1:ℝ)^i * s i)]
        apply Eq.trans _ (hs _ ht)
        unfold oddBalance at *
        apply Finset.sum_congr rfl
        intro i _
        rw [nsmul_eq_mul]
        ring
  · apply Finset.sum_eq_zero
    intro X hx
    exact mul_eq_zero_of_right _ (ite_eq_right fun h => hr
      (Finset.Subset.trans h (Finset.mem_powerset.mp hx)))
theorem core_balance (he : Even R.card) (hd : Disjoint R T)
    (hs : ∀ X ⊆ R ∪ T, ¬ R ⊆ X → q X = 0)
    (hq : parityRows q) :
    ∀ B ⊆ T, ¬ Even B.card → (∑ V ∈ B.powerset, phase V * q (R ∪ V)) = 0 := by
  intro B hb ho
  have hd' := Finset.disjoint_of_subset_right hb hd
  have ha : ¬ Even (R ∪ B).card := by
    rw [Finset.card_union_of_disjoint hd']
    rw [Nat.even_iff] at he ho ⊢
    omega
  have hz := hq _ ha
  rw [support_column_sum,core_sum he hd' (fun X hx => hs X (Finset.Subset.trans hx
    (Finset.union_subset_union (Finset.Subset.refl R) hb)))] at hz
  exact (mul_eq_zero.mp hz).resolve_right (by unfold phase; exact pow_ne_zero _ (by norm_num))

end StarMoments
