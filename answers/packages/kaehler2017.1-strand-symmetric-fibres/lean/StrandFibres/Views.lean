module

public import StrandFibres.Basis

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι R : Type*} [Fintype ι]

theorem paired_coefficients (p q : ι → ℝ) (B C D F : Table ι)
    (hB : RowIndependent B) (hD : RowIndependent D)
    (h : joint p (serial C D) B = joint q D (serial F B)) :
    ∀ i k, p i * C i k = q k * F k i := by
  have he (j : ι) : (fun i => p i * serial C D i j) =
      fun i => ∑ k, q k * F k i * D k j := by
    apply flow_injective hB
    funext x
    refine (congrFun (congrFun h j) x).trans ?_
    simp only [joint,observation,serial,flow,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  intro i
  apply congrFun
  apply flow_injective hD
  funext j
  simpa only [serial,flow,Finset.mul_sum,mul_assoc] using congrFun (he j) i

theorem supported_permutation (p q : ι → ℝ) (w v : R → ι → ℝ)
    (hq : ∀ i, 0 < q i) (hw : Separated p w)
    (C F : Table ι) (hC : Normal C) (hF : Normal F)
    (h : ∀ i k, p i * C i k = q k * F k i)
    (he : ∀ r i k, w r i * C i k = v r k * F k i) :
    ∃ ρ : Equiv.Perm ι, (∀ i, C i = identityTable ι (ρ i)) ∧
      (∀ i, F (ρ i) = identityTable ι i) ∧
      (∀ i, p i = q (ρ i)) ∧ ∀ r i, w r i = v r (ρ i) := by
  have support (i k : ι) (hc : C i k ≠ 0) (r : R) :
      w r i * q k = v r k * p i := by
    apply mul_right_cancel₀ hc
    linear_combination q k * he r i k - v r k * h i k
  have unique (i j k : ι) (hi : C i k ≠ 0) (hj : C j k ≠ 0) : i = j := by
    apply hw
    intro r
    apply mul_right_cancel₀ (hq k).ne'
    linear_combination p j * support i k hi r - p i * support j k hj r
  have ex (i : ι) : ∃ k, C i k ≠ 0 := by
    by_contra! hn
    simpa [hn] using hC i
  choose f hf using ex
  have hinj : Function.Injective f := by
    intro i j eq
    exact unique i j (f j) (eq ▸ hf i) (hf j)
  let ρ := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  have off (i j : ι) (hij : i ≠ j) : C i (ρ j) = 0 :=
    by_contra fun hn => hij (unique i j (ρ j) hn (hf j))
  have unit (g : ι → ℝ) (i : ι) (hs : ∑ j, g j = 1)
      (hz : ∀ j, j ≠ i → g j = 0) : g = identityTable ι i := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Finset.sum_eq_single i (fun k _ hk => hz k hk) (by simp)] at hs
      simpa [identityTable] using hs
    · simp [identityTable,hz j hj,Ne.symm hj]
  have h₁ (i : ι) : C i = identityTable ι (ρ i) := by
    apply unit _ _ (hC i)
    intro j
    obtain ⟨k,rfl⟩ := ρ.surjective j
    exact fun hn => off i k (fun eq => hn (congrArg ρ eq.symm))
  have h₂ (i : ι) : F (ρ i) = identityTable ι i := by
    apply unit _ _ (hF (ρ i))
    intro j hj
    have hz := (h j (ρ i)).symm
    rw [off j i hj,mul_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hq (ρ i)).ne'
  refine ⟨ρ,h₁,h₂,?_,?_⟩
  · intro i
    simpa [h₁ i,h₂ i,identityTable] using h i (ρ i)
  · intro r i
    simpa [h₁ i,h₂ i,identityTable] using he r i (ρ i)

/-- `thm:views` Separating weights identify the view matrices up to a common permutation. -/
theorem identify_views (p q : ι → ℝ) (w v : R → ι → ℝ)
    (A B D E : Table ι) (hq : ∀ i, 0 < q i) (hw : Separated p w)
    (hA : Normal A) (hB : Regular B) (hD : Regular D) (hE : Normal E)
    (h : joint p A B = joint q D E)
    (he : ∀ r, joint (w r) A B = joint (v r) D E) :
    ∃ ρ : Equiv.Perm ι, (∀ i, p i = q (ρ i)) ∧
      (∀ r i, w r i = v r (ρ i)) ∧ Aligned A D ρ ∧ Aligned B E ρ := by
  obtain ⟨C,hC,hCn⟩ := factors hD.2.1 hD.1 hA
  obtain ⟨F,hF,hFn⟩ := factors hB.2.1 hB.1 hE
  rw [hC,hF] at h he
  obtain ⟨ρ,h₁,h₂,hp,hv⟩ := supported_permutation p q w v hq hw C F hCn hFn
    (paired_coefficients p q B C D F hB.2.1 hD.2.1 h)
    (fun r => paired_coefficients _ _ B C D F hB.2.1 hD.2.1 (he r))
  refine ⟨ρ,hp,hv,?_,?_⟩
  · intro i j
    rw [hC,serial,h₁,flow_delta]
  · intro i j
    rw [hF,serial,h₂,flow_delta]

theorem complementary_view (c : Equiv.Perm ι) (p : ι → ℝ) (A B : Table ι)
    (hA : SymmetricUnder c A) (hB : SymmetricUnder c B) (x y : ι) :
    joint (p ∘ c) A B x y = joint p A B (c x) (c y) := by
  apply Fintype.sum_equiv c
  intro i
  simp only [Function.comp_apply,hA i x,hB i y]

/-- `cor:pair` The complemented joint table yields the second view under strand symmetry. -/
theorem identify_pair (c : Equiv.Perm ι) (p q : ι → ℝ) (A B D E : Table ι)
    (hq : ∀ i, 0 < q i) (hs : Simple c p)
    (hA : Normal A) (hB : Regular B) (hD : Regular D) (hE : Normal E)
    (a : SymmetricUnder c A) (b : SymmetricUnder c B)
    (d : SymmetricUnder c D) (e : SymmetricUnder c E)
    (h : joint p A B = joint q D E) :
    ∃ ρ : Equiv.Perm ι, Supports c p q ρ ∧ Aligned A D ρ ∧ Aligned B E ρ := by
  obtain ⟨ρ,hp,hv,h₁,h₂⟩ := identify_views p q (fun _ : Unit => p ∘ c)
    (fun _ => q ∘ c) A B D E hq (fun i j hh => hs i j (hh ())) hA hB hD hE h
    (by
      intro _
      funext x y
      rw [complementary_view c p A B a b,complementary_view c q D E d e,h])
  exact ⟨ρ, fun i => ⟨hp i,hv () i⟩,h₁,h₂⟩

end StrandFibres
