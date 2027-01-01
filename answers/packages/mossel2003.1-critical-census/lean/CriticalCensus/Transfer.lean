module

public import CriticalCensus.Survival

@[expose] public noncomputable section

namespace CriticalCensus

private theorem forest_diff {q : ℕ} {M : Channel q} (hM : Stochastic M)
    (b n : ℕ) (x : Level q) (f g a : Level q → ℝ)
    (h : ∀ t, t.length = b^n * x.length → |f t - g t| ≤ a t) :
    |forest b M n x f - forest b M n x g| ≤ forest b M n x a := by
  apply abs_le.mpr
  constructor
  · rw [neg_le, neg_sub, ← forest_sub]
    exact forest_mono hM b n x fun t ht =>
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact h t ht)
  · rw [← forest_sub]
    exact forest_mono hM b n x fun t ht => (le_abs_self _).trans (h t ht)

private theorem compare_list {q b n : ℕ} {M : Channel q} {R : Set (Fin q)}
    {a : Fin q} (hM : Stochastic M) (ha : a ∈ R) {δ : ℝ}
    (hd : ∀ i ∈ R, ∀ j ∈ R, distance b M n i j ≤ δ)
    (f : Counts q → ℝ) (hf : box f) (xs : Level q) (hx : ∀ i ∈ xs, i ∈ R) :
    |forest b M n xs (fun t => f (counts t)) -
      forest b M n (List.replicate xs.length a) (fun t => f (counts t))| ≤
        xs.length * δ := by
  induction xs generalizing f with
  | nil => simp
  | cons i t ih =>
    have hi := hx i (by simp)
    have ht : ∀ j ∈ t, j ∈ R := fun j hj => hx j (by simp [hj])
    let g := fun c => forest b M n t (fun z => f (c + counts z))
    have hg : box g := fun c => forest_box hM b n t fun z => hf (c + counts z)
    have h₁ := (le_distance hM b n i a hg).trans (hd i hi a ha)
    let u := List.replicate t.length a
    have h₂ := forest_diff hM b n [a] (fun w => g (counts w))
      (fun w => forest b M n u (fun z => f (counts w + counts z)))
      (fun _ => (t.length : ℝ) * δ)
      (fun w _ => ih (fun c => f (counts w + c)) (fun c => hf _) ht)
    rw [forest_const hM] at h₂
    rw [List.length_cons, List.replicate_succ, show i :: t = [i] ++ t from rfl,
      show a :: List.replicate t.length a = [a] ++ u from rfl, forest_append hM,
      forest_append hM]
    simp only [counts_append, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact (abs_sub_le _ (law b M n a g) _).trans (add_le_add h₁ h₂)

private theorem compare_cut {q b n : ℕ} {M : Channel q} {R : Set (Fin q)}
    {a : Fin q} (hM : Stochastic M) (ha : a ∈ R) {δ : ℝ} (hp : 0 ≤ δ)
    (hd : ∀ i ∈ R, ∀ j ∈ R, distance b M n i j ≤ δ)
    (f : Counts q → ℝ) (hf : box f) (k : ℕ) (i : Fin q) :
    |law b M (k+n) i f - forest b M n (List.replicate (b^k) a) (fun t => f (counts t))| ≤
      survival b M R k i + ((b^k : ℕ) : ℝ) * δ := by
  classical
  let Z := forest b M n (List.replicate (b^k) a) (fun t => f (counts t))
  have bound := forest_diff hM b k [i] (fun xs => forest b M n xs (fun t => f (counts t)))
    (fun _ => Z) (fun xs => live R (counts xs) + ((b^k : ℕ) : ℝ) * δ)
  simp only [forest_const hM, forest_add, List.length_singleton, mul_one] at bound
  unfold survival law
  rw [forest_split]
  refine bound ?_
  intro xs hxs
  unfold live
  split
  · have h₁ : 0 ≤ Z ∧ Z ≤ 1 := forest_box hM b n _ (f := fun t => f (counts t)) fun _ => hf _
    have h₂ := forest_box hM b n xs (f := fun t => f (counts t)) fun _ => hf _
    have h₃ : 0 ≤ ((b^k : ℕ) : ℝ) * δ := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i hr
    have hx : ∀ j ∈ xs, j ∈ R := by
      intro j hj
      by_contra hj'
      exact hr ⟨j, hj', List.count_pos_iff.mpr hj⟩
    rw [zero_add]
    have cmp := compare_list hM ha hd f hf xs hx
    rw [hxs] at cmp
    exact cmp

/-- **Lemma 15** (`lem:transfer`). Transfer from a closed set by extinction of its complement. -/
theorem census_reduction {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ Extinct b M R := by
  obtain ⟨a, ha⟩ := hne
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun i => ?_⟩
    have hbox : box (live R) := by
      intro x
      unfold live
      split <;> norm_num
    have ht := (le_distance hM b N i a hbox).trans (hN N le_rfl i trivial a trivial)
    change |survival b M R N i - survival b M R N a| ≤ ε at ht
    rw [survival_closed hM hR N ha, sub_zero] at ht
    exact (le_abs_self _).trans ht
  · intro h ε hε
    obtain ⟨k, hk⟩ := h (ε/4) (by positivity)
    let m := ((b^k : ℕ) : ℝ)
    let δ := (ε/4) / (m+1)
    have hm : 0 ≤ m := by unfold m; positivity
    have hp : 0 < δ := by unfold δ; positivity
    have hc : m * δ ≤ ε / 4 := by
      have he : (m+1) * δ = ε / 4 := mul_div_cancel₀ _ (by linarith)
      linarith
    obtain ⟨N,hN⟩ := hF δ hp
    refine ⟨k+N, ?_⟩
    intro n hn i _ j _
    obtain ⟨l, rfl⟩ : ∃ l, n = k + l := ⟨n-k, by omega⟩
    apply distance_le
    intro f hf
    have cmp := compare_cut hM ha hp.le (hN l (by omega)) f hf k
    let Z := forest b M l (List.replicate (b^k) a) (fun t => f (counts t))
    have hi : |law b M (k+l) i f - Z| ≤ ε/4 + ε/4 :=
      (cmp i).trans (add_le_add (hk i) hc)
    have hj : |law b M (k+l) j f - Z| ≤ ε/4 + ε/4 :=
      (cmp j).trans (add_le_add (hk j) hc)
    rw [abs_sub_comm] at hj
    exact (abs_sub_le _ Z _).trans (by linarith)

end CriticalCensus
