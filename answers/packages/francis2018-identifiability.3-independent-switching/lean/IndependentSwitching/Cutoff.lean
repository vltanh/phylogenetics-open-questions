module

public import IndependentSwitching.Lumping

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {A V : Type*} [AddCommGroup V] [Module ℝ V]

def shortSpan (v : List A → V) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ { x | ∃ w, w.length ≤ n ∧ v w = x }

theorem span_mono (v : List A → V) {m n : ℕ} (h : m ≤ n) :
    shortSpan v m ≤ shortSpan v n := by
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem plateau (v : List A → V) (L : A → V →ₗ[ℝ] V)
    (hL : ∀ a w, L a (v w) = v (a :: w)) (m : ℕ)
    (h : shortSpan v m = shortSpan v (m+1)) : ∀ w, v w ∈ shortSpan v m := by
  have hs (a : A) (x : V) (hx : x ∈ shortSpan v m) : L a x ∈ shortSpan v m := by
    rw [h]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w,hw,rfl⟩
      rw [hL]
      exact Submodule.subset_span ⟨a :: w,Nat.succ_le_succ hw,rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  intro w
  induction w with
  | nil => exact Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩
  | cons a w ih =>
    rw [← hL]
    exact hs _ _ ih

theorem length_span [FiniteDimensional ℝ V] (v : List A → V) (L : A → V →ₗ[ℝ] V)
    (hL : ∀ a w, L a (v w) = v (a :: w)) (h0 : v [] ≠ 0) (n : ℕ)
    (hd : Module.finrank ℝ V ≤ n+1) : ∀ w, v w ∈ shortSpan v n := by
  by_cases he : ∃ m, m < n ∧ shortSpan v m = shortSpan v (m+1)
  · obtain ⟨m,hm,h⟩ := he
    exact fun w => span_mono v hm.le (plateau v L hL m h w)
  have hr (m : ℕ) (hm : m ≤ n) : m+1 ≤ Module.finrank ℝ (shortSpan v m) := by
    induction m with
    | zero =>
      apply Submodule.one_le_finrank_iff.mpr
      intro h
      have ha : v [] ∈ shortSpan v 0 := Submodule.subset_span ⟨[],le_rfl,rfl⟩
      rw [h,Submodule.mem_bot] at ha
      exact h0 ha
    | succ m ih =>
      have hs := span_mono v (Nat.le_succ m)
      have lt : Module.finrank ℝ (shortSpan v m) < Module.finrank ℝ (shortSpan v (m+1)) :=
        lt_of_not_ge fun hn => he ⟨m,hm,Submodule.eq_of_le_of_finrank_le hs hn⟩
      exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hm)) |>.trans (Nat.succ_le_of_lt lt)
  rw [Submodule.eq_top_of_finrank_eq (le_antisymm (shortSpan v n).finrank_le
    (hd.trans (hr n le_rfl)))]
  exact fun _ => Submodule.mem_top

variable {S T : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T]

omit [Nonempty T] in
theorem finite_law (M : Model S A) (N : Model T A) (n : ℕ)
    (hsize : Fintype.card S + Fintype.card T ≤ n+1) :
    SameWordLaw M N ↔ ∀ w : List A, w.length ≤ n →
      wordProbability M w = wordProbability N w := by
  constructor
  · exact fun h w _ => h w
  intro he w
  let v (u : List A) := (wordVector M u, wordVector N u)
  let L (a : A) := LinearMap.prodMap (observationMap M a) (observationMap N a)
  have hL (a : A) (u : List A) : L a (v u) = v (a :: u) :=
    Prod.ext (observationMap_word M a u) (observationMap_word N a u)
  have h0 : v [] ≠ 0 := by
    intro hz
    obtain ⟨s⟩ := ‹Nonempty S›
    have hs := congrFun (congrArg Prod.fst hz) s
    simp [v,wordVector] at hs
  have hw := length_span v L hL h0 n
    (by rwa [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi]) w
  have eq (x : (S → ℝ) × (T → ℝ)) (hx : x ∈ shortSpan v n) :
      uniformWeight S * ∑ i, x.1 i = uniformWeight T * ∑ j, x.2 j := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u,hu,rfl⟩
      exact he u hu
    · simp
    · intro x y _ _ hx hy
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib,mul_add,hx,hy]
    · intro a x _ hx
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      rw [mul_left_comm,hx,mul_left_comm]
  exact eq _ hw

omit [Nonempty S] in
theorem marginalize (M : Model S A) (w : List A) :
    ∑ a, wordProbability M (a :: w) = wordProbability M w := by
  simp only [wordProbability,wordVector,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,M.emission_sum,one_mul]
  have he := transition_selfAdjoint M (wordVector M w) 1
  rw [transition_one,dotProduct_one,dotProduct_one] at he
  rw [he]

omit [Nonempty T] in
/-- `thm:block` A single block length decides equality of all word laws. -/
theorem block_law (M : Model S A) (N : Model T A) (n : ℕ)
    (hsize : Fintype.card S + Fintype.card T ≤ n+1) :
    SameWordLaw M N ↔ ∀ w : List A, w.length = n →
      wordProbability M w = wordProbability N w := by
  constructor
  · exact fun h w _ => h w
  intro h
  apply (finite_law M N n hsize).mpr
  have extend (m : ℕ) (w : List A) (he : w.length + m = n) :
      wordProbability M w = wordProbability N w := by
    induction m generalizing w with
    | zero => exact h w he
    | succ m ih =>
      rw [← marginalize M w,← marginalize N w]
      apply Finset.sum_congr rfl
      intro a _
      exact ih (a :: w) (by simp only [List.length_cons]; omega)
  exact fun w hw => extend (n-w.length) w (Nat.add_sub_of_le hw)

omit [Nonempty S] [Nonempty T] in
theorem law_transport (M : Model S A) (N : Model T A) (e : S ≃ T)
    (he : ∀ i a, M.emission i a = N.emission (e i) a)
    (ht : ∀ i j, M.transition i j = N.transition (e i) (e j)) : SameWordLaw M N := by
  have hv (w : List A) (i : S) : wordVector M w i = wordVector N w (e i) := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      simp only [wordVector,he]
      congr 1
      apply Fintype.sum_equiv e
      intro j
      exact congrArg₂ (· * ·) (ht i j) (ih j)
  intro w
  rw [wordProbability,wordProbability,uniformWeight,uniformWeight,Fintype.card_congr e]
  exact congrArg _ (Fintype.sum_equiv e _ _ (hv w))

/-- `thm:block` A block with the stated length identifies a separated nonsingular model. -/
theorem block_identification (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (hN : Nonsingular N) (he : Separated M) (hf : Separated N)
    (n : ℕ) (hsize : Fintype.card S + Fintype.card T ≤ n+1) :
    (∀ w : List A, w.length = n → wordProbability M w = wordProbability N w) ↔
      ∃ e : S ≃ T, (∀ i a, M.emission i a = N.emission (e i) a) ∧
        (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  rw [← block_law M N n hsize]
  constructor
  · exact hmm_identifiable M N hM hN he hf
  · rintro ⟨e,h₁,h₂⟩
    exact law_transport M N e h₁ h₂

end IndependentSwitching
