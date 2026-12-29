module

public import StarMoments.Triples

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ}

/-- `lem:packing` Distinct profiles have a feasible midpoint. -/
theorem average_star (f : Locations k m ↪ Fin n) (hk : 0 < k) (hm : 0 < m)
    (a b : Choices k m) (h : a ≠ b) :
    InStar n (meanProfile (outsidePoint f a) (outsidePoint f b)) := by
  have hn := outside_normalized f a hk hm
  have hn' := outside_normalized f b hk hm
  apply (full_iff_halfspaces _).mpr
  refine ⟨⟨by norm_num [meanProfile,hn.1,hn'.1],?_⟩,?_⟩
  · intro A hA
    rw [meanProfile,hn.2 A hA,hn'.2 A hA,add_zero,zero_div]
  obtain ⟨i,j,hij⟩ : ∃ i j, a i j ≠ b i j := by
    by_contra! hn
    exact h (funext fun i => funext fun j => hn i j)
  intro p hp
  have h0 := ((full_rows_iff _).mp hp).1.1
  have ht : 2 * p ∅ ≤ p (matching f i) + p (spoke f i j (a i j)) +
      p (spoke f i j (b i j)) := by
    have ht := triangle_budget hp (f (.inl (i,false))) (f (.inl (i,true))) (f (.inr j))
      (by simp) (by simp) (by simp)
    cases ha : a i j <;> cases hb : b i j <;> simp [ha,hb] at hij
    · exact ht
    · rw [add_right_comm]; exact ht
  have h1 : p (matching f i) + p (spoke f i j (a i j)) ≤ ∑ e, p (edges f a e) := by
    have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => p (edges f a e))
      (Finset.subset_univ ({.inl i,.inr (i,j)} : Finset (Index k m)))
      (fun e _ _ => h0 _)
    simpa [edges] using hl
  have h2 : p (spoke f i j (b i j)) ≤ ∑ e, p (edges f b e) :=
    by simpa [edges] using Finset.single_le_sum (f := fun e => p (edges f b e)) (fun _ _ => h0 _)
        (Finset.mem_univ (Sum.inr (i,j) : Index k m))
  rw [score_mean,score_outside hp,score_outside hp,← add_div]
  exact div_nonneg (div_nonneg (by linarith) (total_pos hk hm).le) (by norm_num)

/-- `thm:size` Tests with midpoint-closed rejection sets obey the lower bound. -/
theorem rejection_count {T : Type} [Fintype T] (hk : 0 < k) (hm : 0 < m)
    (hn : 2*k + m ≤ n) (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    2 ^ (k*m) ≤ Fintype.card T := by
  obtain ⟨f⟩ : Nonempty (Locations k m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Locations,mul_comm k] using hn)
  have hbad (a : Choices k m) : ∃ j, ¬ P j (outsidePoint f a) := by
    by_contra! hh
    exact outside_not_star f a hk hm ((hdesc _ (outside_normalized f a hk hm)).mpr hh)
  choose t ht using hbad
  have hinj : Function.Injective t := by
    intro a b he
    by_contra hab
    have hs := average_star f hk hm a b hab
    have hpass := ((hdesc _ ((full_iff_halfspaces _).mp hs).1).mp hs) (t a)
    exact hconv (t a) _ _ (ht a) (he.symm ▸ ht b) hpass
  simpa [Choices,Fintype.card_fun,← pow_mul,mul_comm m] using Fintype.card_le_of_injective t hinj

/-- `thm:size` Every full halfspace description has the stated size lower bound. -/
theorem halfspace_count {T : Type} [Fintype T] (hk : 0 < k) (hm : 0 < m)
    (hn : 2*k + m ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ (k*m) ≤ Fintype.card T := by
  apply rejection_count hk hm hn (fun j q => b j ≤ pair (c j) q) hdesc
  intro j q r hq hr
  unfold meanProfile
  rw [pair_mean]
  linarith

/-- `thm:size` The construction meets the same necessary lower bound. -/
theorem rows_lower_bound (hk : 0 < k) (hm : 0 < m) (hn : 2*k + m ≤ n) :
    2 ^ (k*m) ≤ (fullRows n).card := by
  have hdesc (q : Profile n) (hq : normalized q) :
      InStar n q ↔ ∀ j : ↥(fullRows n), 0 ≤ score j.val q := by
    rw [full_iff_halfspaces,fullHalfspaces,and_iff_right hq]
    exact ⟨fun h j => h _ j.property,fun h p hp => h ⟨p,hp⟩⟩
  have hc (j : ↥(fullRows n)) (q r : Profile n) (hq : ¬0 ≤ score j.val q)
      (hr : ¬0 ≤ score j.val r) : ¬0 ≤ score j.val (meanProfile q r) := by
    rw [score_mean]
    linarith
  rw [← Fintype.card_coe]
  exact rejection_count hk hm hn (fun (j : ↥(fullRows n)) q => 0 ≤ score j.val q) hdesc hc

/-- `thm:size` Distinct supports bound the output size. -/
theorem rows_upper_bound (n : ℕ) : (fullRows n).card ≤ 2 ^ (2 ^ n) := by
  have hi : Function.Injective (fun p : ↥(fullRows n) => active p.val) := by
    intro p q he
    have hp : elementary ((oddList n).map column) p.val := ((rows_spec _).1 _).mp p.property
    have hq := ((full_rows_iff _).mp q.property).1
    exact Subtype.ext (hp.2 _ hq (by rw [show active p.val = active q.val from he])).symm
  rw [← Fintype.card_coe]
  have hcard := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_finset,Fintype.card_finset,Fintype.card_fin] at hcard
  exact hcard

end StarMoments
