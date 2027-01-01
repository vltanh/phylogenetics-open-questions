module

public import HammingPartitions.Spread

/-! Counting spurious Boolean restrictions by the dimension of the remaining
space of differences. Each new observation either tests a fixed restriction
or lowers the dimension in both branches. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical Module

variable {m n k r : ℕ}

private def evaluate (w : Word k r) : Coefficient k r →ₗ[ℝ] ℝ where
  toFun v := ev v w
  map_add' v u := by simp [ev, Finset.sum_add_distrib]
  map_smul' c v := by simp [ev, Finset.mul_sum]

private lemma mpos {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : law p)
    (C : Ω → Prop) : 0 ≤ mass p C :=
  Finset.sum_nonneg fun x _ => by split <;> [exact hp.1 x; exact le_rfl]

private lemma mmono {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : law p)
    {C D : Ω → Prop} (h : ∀ x, C x → D x) : mass p C ≤ mass p D :=
  Finset.sum_le_sum fun x _ => by
    by_cases hx : C x
    · simp [hx, h x hx]
    · simp only [ite_eq_right hx]
      split <;> [exact hp.1 x; exact le_rfl]

private lemma msplit {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : law p)
    {C D F : Ω → Prop} (h : ∀ x, C x → D x ∨ F x) :
    mass p C ≤ mass p D + mass p F := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by
    have ha := hp.1 x
    by_cases hc : C x
    · rcases h x hc with hd | hf
      · simp only [ite_eq_left hc, ite_eq_left hd]
        split <;> linarith
      · simp only [ite_eq_left hc, ite_eq_left hf]
        split <;> linarith
    · simp only [ite_eq_right hc]
      split_ifs <;> linarith

private lemma history_succ (order : Fin m → Fin n) (z : Alignment m k r)
    (i : Fin m) (w : Word k r) (x : Alignment n k r) :
    history order (i.val + 1) (Function.update z i w) x ↔
      history order i.val z x ∧ x (order i) = w := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, by simpa using h i (Nat.lt_succ_self i.val)⟩
    have hij : j ≠ i := ne_of_lt hj
    simpa only [Function.update_of_ne hij] using h j (Nat.lt_succ_of_lt hj)
  · rintro ⟨h, hw⟩ j hj
    by_cases he : j = i
    · subst j
      simpa only [Function.update_self] using hw
    · rw [Function.update_of_ne he]
      exact h j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun heq => he (Fin.ext heq)))

private def survives (order : Fin m → Fin n) (S : Set (Coefficient k r))
    (x : Alignment n k r) : Prop :=
  ∃ v ∈ S, ∀ i, bit (ev v (x (order i)))

private lemma restrict_dim (K : Submodule ℝ (Coefficient k r)) (w : Word k r)
    (h : ¬ K ≤ LinearMap.ker (evaluate w))
    {L : ℝ} (hL : 1 ≤ L) :
    L ^ finrank ℝ (K ⊓ LinearMap.ker (evaluate w) : Submodule ℝ (Coefficient k r)) * L ≤
      L ^ finrank ℝ K := by
  rw [← pow_succ]
  apply pow_le_pow_right₀ hL
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge inf_le_left (fun h' => h (le_trans h' inf_le_right))

private lemma next_branch (S : Set (Coefficient k r)) (K : Submodule ℝ (Coefficient k r))
    (hK : ∀ u ∈ S, ∀ v ∈ S, u - v ∈ K) (w : Word k r) (b : ℝ) :
    ∀ u ∈ {v ∈ S | ev v w = b}, ∀ v ∈ {v ∈ S | ev v w = b},
      u - v ∈ K ⊓ LinearMap.ker (evaluate w) := by
  rintro u ⟨hu, eu⟩ v ⟨hv, ev'⟩
  refine ⟨hK u hu v hv, LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (eu.trans ev'.symm)

private lemma fixed_test (S : Set (Coefficient k r)) (K : Submodule ℝ (Coefficient k r))
    (hK : ∀ u ∈ S, ∀ v ∈ S, u - v ∈ K) (w : Word k r)
    (h : K ≤ LinearMap.ker (evaluate w)) (v : Coefficient k r) (hv : v ∈ S)
    (u : Coefficient k r) (hu : u ∈ S) (hb : bit (ev u w)) : bit (ev v w) := by
  have he := LinearMap.mem_ker.mp (h (hK u hu v hv))
  rw [map_sub] at he
  rwa [← show ev u w = ev v w from sub_eq_zero.mp he]

private lemma drop_estimate {γ Q R : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (K : Submodule ℝ (Coefficient k r)) (w : Word k r)
    (hf : ¬ K ≤ LinearMap.ker (evaluate w)) :
    let B : Submodule ℝ (Coefficient k r) := K ⊓ LinearMap.ker (evaluate w)
    let cost := (4 / γ) ^ finrank ℝ B * R * Q
    cost + cost ≤ (4 / γ) ^ finrank ℝ K * R * (γ / 2 * Q) := by
  dsimp only
  have hL : 1 ≤ 4 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hh := restrict_dim K w hf hL
  calc
    _ = ((4 / γ) ^ finrank ℝ (K ⊓ LinearMap.ker (evaluate w) :
          Submodule ℝ (Coefficient k r)) * (4 / γ)) * R * (γ / 2 * Q) := by
            field_simp
            ring
    _ ≤ _ := by gcongr

private lemma survival_bound (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) (j i : ℕ) (hi : i + j = m)
    (z : Alignment m k r) (S : Set (Coefficient k r))
    (hb : ∀ v ∈ S, ¬ ∀ w, bit (ev v w)) (K : Submodule ℝ (Coefficient k r))
    (hK : ∀ u ∈ S, ∀ v ∈ S, u - v ∈ K) :
    mass p (fun x => history order i z x ∧ survives order S x) ≤
      (4 / γ) ^ finrank ℝ K * (1 - γ / 2) ^ j * mass p (history order i z) := by
  have hL : 1 ≤ 4 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hrho : 0 ≤ 1 - γ / 2 := by linarith
  induction j generalizing i z S K with
  | zero =>
    rw [pow_zero, mul_one]
    exact le_trans (mmono hp fun _ h => h.1)
      (le_mul_of_one_le_left (mpos hp _) (one_le_pow₀ hL))
  | succ j ih =>
    by_cases hne : S.Nonempty
    swap
    · have hnot : ∀ x, ¬ survives order S x := fun _ ⟨v,hv,_⟩ => hne ⟨v,hv⟩
      have hm := mpos hp (history order i z)
      simp only [hnot, and_false, show mass p (fun _ => False) = 0 by simp [mass]]
      positivity
    obtain ⟨v, hv⟩ := hne
    let a : Fin m := ⟨i, by omega⟩
    let C := history order i z
    let row := fun x : Alignment n k r => x (order a)
    let D := fun x => C x ∧ bit (ev v (row x))
    let A := (4 / γ) ^ finrank ℝ K * (1 - γ / 2) ^ j
    have hA : 0 ≤ A := by unfold A; positivity
    have hw (w : Word k r) :
        mass p (fun x => (C x ∧ survives order S x) ∧ row x = w) ≤
          A * (mass p (fun x => D x ∧ row x = w) +
            γ / 2 * mass p (fun x => C x ∧ row x = w)) := by
      let C' := history order (i+1) (Function.update z a w)
      have he (x) : C' x ↔ C x ∧ row x = w := history_succ order z a w x
      have eqC : mass p C' = mass p (fun x => C x ∧ row x = w) := by
        rw [show C' = (fun x => C x ∧ row x = w) from funext fun x => propext (he x)]
      by_cases hf : K ≤ LinearMap.ker (evaluate w)
      · have hcost := ih (i+1) (by omega) (Function.update z a w) S hb K hK
        have htest : mass p (fun x => (C x ∧ survives order S x) ∧ row x = w) ≤
            A * mass p (fun x => D x ∧ row x = w) := by
          by_cases ht : bit (ev v w)
          · have heq : (fun x => D x ∧ row x = w) = C' := by
              funext x
              apply propext
              rw [he]
              exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rwa [h.2]⟩,h.2⟩⟩
            rw [heq]
            exact le_trans (mmono hp fun x h => ⟨(he x).mpr ⟨h.1.1, h.2⟩, h.1.2⟩) hcost
          · have hz (x) : ¬ ((C x ∧ survives order S x) ∧ row x = w) := by
              rintro ⟨⟨_,u,hu,hsu⟩,heq⟩
              apply ht
              exact fixed_test S K hK w hf v hv u hu (heq ▸ (show bit (ev u (row x)) from hsu a))
            have hm : mass p (fun x => (C x ∧ survives order S x) ∧ row x = w) = 0 := by
              simp [mass, hz]
            rw [hm]
            exact mul_nonneg hA (mpos hp _)
        exact htest.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (mpos hp _))) hA)
      · let B : Submodule ℝ (Coefficient k r) := K ⊓ LinearMap.ker (evaluate w)
        let Sb := fun b : ℝ => {u ∈ S | ev u w = b}
        let E := fun b x => C' x ∧ survives order (Sb b) x
        have hcost (b : ℝ) : mass p (E b) ≤
            (4 / γ) ^ finrank ℝ B * (1 - γ / 2) ^ j * mass p C' :=
          ih (i+1) (by omega) (Function.update z a w) (Sb b) (fun u hu => hb u hu.1)
            B (next_branch S K hK w b)
        have hm : mass p (fun x => (C x ∧ survives order S x) ∧ row x = w) ≤
            mass p (E 0) + mass p (E 1) := by
          apply msplit hp
          rintro x ⟨⟨hcx,u,hu,hsu⟩,heq⟩
          have hcw := (he x).mpr ⟨hcx,heq⟩
          have hu' : bit (ev u w) := heq ▸ (show bit (ev u (row x)) from hsu a)
          rcases hu' with h | h
          · exact Or.inl ⟨hcw, u, ⟨hu,h⟩, hsu⟩
          · exact Or.inr ⟨hcw, u, ⟨hu,h⟩, hsu⟩
        rw [← eqC]
        exact hm.trans ((add_le_add (hcost 0) (hcost 1)).trans
          ((drop_estimate hγ h1 (mpos hp C') (pow_nonneg hrho j) K w hf).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mpos hp _)) hA)))
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ => hw w
    rw [spread_mass_total, ← Finset.mul_sum, Finset.sum_add_distrib, spread_mass_total,
      ← Finset.mul_sum, spread_mass_total] at hsum
    have ht : mass p D ≤ (1 - γ) * mass p C := test_bound p hp order γ hs a z v hk (hb v hv)
    refine hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add_left ht _) hA).trans ?_)
    change A * ((1 - γ) * mass p C + γ / 2 * mass p C) ≤
      (4 / γ) ^ finrank ℝ K * (1 - γ / 2) ^ (j+1) * mass p C
    unfold A
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Dimension induction for a finite sample of words. Paper `lem:dimension`. -/
theorem randomized_span_rigidity (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) :
    mass p (fun x => ¬ good x) ≤ errorBound m k r γ := by
  have : Nonempty (Alignment n k r) := by
    by_contra hempty
    let : IsEmpty (Alignment n k r) := not_nonempty_iff.mp hempty
    simpa using hp.2
  obtain ⟨x₀⟩ := ‹Nonempty (Alignment n k r)›
  let z : Alignment m k r := fun j => x₀ (order j)
  let S : Set (Coefficient k r) := {v | ¬ ∀ w, bit (ev v w)}
  have h := survival_bound p hp order γ hγ h1 hs hk m 0 (zero_add m) z S
    (fun _ h => h) ⊤ (by simp)
  have hone : mass p (history order 0 z) = 1 := by
    simpa [mass, history] using hp.2
  rw [hone, mul_one, finrank_top, finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  refine le_trans (mmono hp ?_) h
  intro x hx
  unfold good at hx
  rw [not_forall] at hx
  obtain ⟨v,hv⟩ := hx
  have ht := not_imp.mp hv
  exact ⟨by simp [history], v, ht.2, fun i => ht.1 (order i)⟩

end HammingPartitions
