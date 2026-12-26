module
public import CompartmentProfiles.Factor

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

/-- `obstruction` Any additive profile tight at both designated words forces nearby associations. -/
theorem additive_diameter {k : ℕ} (hk : 0 < k) (c : ℝ) (u : BlockSite k → Bool → ℝ)
    (a b : Association k) (ε : ℝ)
    (h : ∀ x, (blockEnvelope x:ℝ) - ε ≤ addClause c u x)
    (ha : addClause c u (indicatorWord a) ≤ blockFloor k + ε)
    (hb : addClause c u (indicatorWord b) ≤ blockFloor k + ε) :
    (dissimilarity a b:ℝ) ≤ 4*ε := by
  obtain ⟨_,hm,hj⟩ := crossing_values hk a b
  have h1 := h (commonWord a b)
  have h2 := h (joinedWord a b)
  rw [hm] at h1
  rw [hj,Nat.cast_add] at h2
  linarith [additive_crossing c u a b]

lemma additive_cover {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    ∃ f : Association k → L, ∀ a b, f a = f b → (dissimilarity a b:ℝ) ≤ 4*ε := by
  choose f hf using fun a => min_at (fun i => addClause (c i) (u i) (indicatorWord a))
  have hu (a) : addClause (c (f a)) (u (f a)) (indicatorWord a) ≤ blockFloor k + ε := by
    have hh := (abs_le.mp (h (indicatorWord a))).2
    rw [(crossing_values hk a a).1] at hh
    rw [← hf]
    unfold additiveEnvelope at hh
    linarith
  refine ⟨f,fun a b hab => additive_diameter hk (c (f a)) (u (f a)) a b ε
    (fun x => ?_) (hu a) (by rw [hab]; exact hu b)⟩
  have hh := (abs_le.mp (h x)).1
  refine le_trans (b := additiveEnvelope c u x) (by linarith) (min_le_at _ _)

/-- `obstruction` Uniform error below one quarter requires at least three profiles per block multiplicatively. -/
theorem additive_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ) (he : ε < 1/4)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    3^k ≤ Fintype.card L := by
  obtain ⟨f,hf⟩ := additive_cover hk c u ε h
  have hi : Function.Injective f := by
    intro a b hab
    have hd : (dissimilarity a b:ℝ) < 1 := by linarith [hf a b hab]
    have h' : dissimilarity a b < 1 := by exact_mod_cast hd
    exact (dissimilarity_zero ..).mp (by omega)
  simpa [Association] using Fintype.card_le_of_injective f hi

lemma weighted_count {k : ℕ} (z : ℝ) (a : Association k) :
    ∑ b : Association k, z^(k-dissimilarity a b) = (z+2)^k := by
  have h (t : Fin 3) : (∑ j : Fin 3, if t = j then z else 1) = z+2 := by
    fin_cases t <;> simp [Fin.sum_univ_succ] <;> ring
  have hp (b : Association k) :
      z^(k-dissimilarity a b) = ∏ i : Fin k, if a i = b i then z else 1 := by
    have hc := card_filter_add_card_filter_not (s := univ) (fun i => a i = b i)
    rw [card_univ,Fintype.card_fin] at hc
    rw [prod_ite,prod_const,prod_const,one_pow,mul_one]
    unfold dissimilarity
    exact congrArg (z ^ ·) (Nat.sub_eq_of_eq_add hc.symm)
  simp_rw [hp]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => Fin 3)
    (fun i j => if a i = j then z else 1)).symm.trans (by simp [h])

/-- `obstruction` A weighted count bounds the size of approximate additive representations. -/
theorem approximate_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε)
    (z : ℝ) (hz : 1 ≤ z) :
    (3:ℝ)^k * z^(k-⌊4*ε⌋₊) ≤ Fintype.card L * (z+2)^k := by
  classical
  obtain ⟨f,hf⟩ := additive_cover hk c u ε h
  have hcenter (i : L) : ∃ a : Association k, ∀ b, f b = i → (dissimilarity a b:ℝ) ≤ 4*ε := by
    by_cases hx : ∃ a, f a = i
    · obtain ⟨a,ha⟩ := hx
      exact ⟨a,fun b hb => hf _ _ (ha.trans hb.symm)⟩
    exact ⟨fun _ => 0, fun b hb => False.elim (hx ⟨b,hb⟩)⟩
  choose a ha using hcenter
  have hz0 := zero_le_one.trans hz
  calc
    _ = ∑ _ : Association k, z^(k-⌊4*ε⌋₊) := by simp [Association]
    _ ≤ ∑ b : Association k, ∑ i : L, z^(k-dissimilarity (a i) b) := by
      refine sum_le_sum fun b _ => le_trans ?_ (single_le_sum
        (f := fun i => z^(k-dissimilarity (a i) b)) (fun _ _ => by positivity) (mem_univ (f b)))
      exact pow_le_pow_right₀ hz (Nat.sub_le_sub_left (Nat.le_floor (ha _ b rfl)) k)
    _ = _ := by rw [sum_comm]; simp [weighted_count]

end CompartmentProfilesProof
