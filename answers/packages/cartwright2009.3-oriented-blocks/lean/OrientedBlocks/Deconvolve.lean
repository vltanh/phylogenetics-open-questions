module

public import OrientedBlocks.InverseDefs
public import OrientedBlocks.Events

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {e f : Emissions σ} {b c : Parameters}
  {count : Mass} {p t : WordPair σ} {k l : WordPair σ → ℝ}

private theorem prefix_or_same {x : List σ} (i : ℕ) :
    (x.take i).length < x.length ∨ x.take i = x := by
  rcases lt_or_ge i x.length with h | h
  · exact Or.inl (by simpa [List.length_take_of_le h.le] using h)
  · exact Or.inr (List.take_of_length_le h)

private theorem suffix_or_same {x : List σ} (i : ℕ) :
    (x.drop i).length < x.length ∨ x.drop i = x := by
  cases i with
  | zero => simp
  | succ i =>
    cases x with
    | nil => simp
    | cons => left; simp

private theorem copied_pair (p t : WordPair σ)
    (h : t.1.length < p.1.length ∨ t.1 = p.1)
    (h' : t.2.length < p.2.length ∨ t.2 = p.2) :
    smaller p t ∨ t = p := by
  rcases h with hx|hx <;> rcases h' with hy|hy
  · exact Or.inl (Nat.add_lt_add hx hy)
  · left; unfold smaller; rw [hy];omega
  · left; unfold smaller; rw [hx];omega
  · exact Or.inr (Prod.ext hx hy)

theorem repeat_order (hk : ∀ t, 0 ≤ k t) (hl : ∀ t, 0 ≤ l t)
    (hs : ∀ t, smaller p t → k t ≤ l t) (hp : k p < l p)
    (he : 0 < k ([],[])) (n : ℕ) :
    repeatedCycles k (n+1) p < repeatedCycles l (n+1) p := by
  let below := fun t => smaller p t ∨ t = p
  have h (t) (ht : below t) : k t ≤ l t := ht.elim (hs t) (fun eq => eq.symm ▸ hp.le)
  have pre (t) (ht : below t) (i j : ℕ) : below (t.1.take i,t.2.take j) := by
    have v := copied_pair t (t.1.take i,t.2.take j) (prefix_or_same _) (prefix_or_same _)
    rcases v with v|v
    · rcases ht with ht|rfl
      · exact Or.inl (lt_trans v ht)
      · exact Or.inl v
    · rwa [v]
  have post (t) (ht : below t) (i j : ℕ) : below (t.1.drop i,t.2.drop j) := by
    have v := copied_pair t (t.1.drop i,t.2.drop j) (suffix_or_same _) (suffix_or_same _)
    rcases v with v|v
    · rcases ht with ht|rfl
      · exact Or.inl (lt_trans v ht)
      · exact Or.inl v
    · rwa [v]
  have hn (n : ℕ) : ∀ t, 0 ≤ repeatedCycles l n t := by
    induction n with
    | zero => exact (empty_sum 1 1).1
    | succ n ih => exact convolve_nonneg ih hl
  have le (n : ℕ) : ∀ t, below t → repeatedCycles k n t ≤ repeatedCycles l n t := by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih =>
      intro t ht
      rw [repeatedCycles,repeatedCycles,convolve,convolve]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul (ih _ (pre t ht i j)) (h _ (post t ht i j))
          (hk _) (hn n _)
  have eh : 0 < repeatedCycles k n ([],[]) := by
    induction n with
    | zero => simp [repeatedCycles,emptyWeight]
    | succ n ih => rw [repeatedCycles,convolve_empty];exact mul_pos ih he
  have self : below p := Or.inr rfl
  have cmp (i j) := mul_le_mul (le n _ (pre p self i j)) (h _ (post p self i j))
    (hk _) (hn n _)
  rw [repeatedCycles,repeatedCycles,convolve,convolve]
  refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => cmp i j) ⟨0,by simp,?_⟩
  refine sum_lt_sum (fun j _ => cmp 0 j) ⟨0,by simp,?_⟩
  simpa using (mul_lt_mul_of_pos_left hp eh).trans_le
    (mul_le_mul_of_nonneg_right (le n _ (by simpa using pre p self 0 0)) (hl p))

variable [Fintype σ]

theorem likelihood_order (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (hb : valid b) (hc' : valid c) (he : validEmissions e) (hf : validEmissions f)
    (hs : ∀ t, smaller p t → cycleWeight b e t ≤ cycleWeight c f t)
    (hp : cycleWeight b e p < cycleWeight c f p) :
    likelihood count b e p < likelihood count c f p := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have ep : 0 < cycleWeight b e ([],[]) := by rw [cycle_silent];exact (silent_range hb).1
  have hr := repeat_order (cycle_sum hb he h0 h0).1 (cycle_sum hc' hf h0 h0).1 hs hp ep
  obtain ⟨n,hn,ht⟩ := hcount
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    refine (likelihood_sum hc hb he p).summable.tsum_lt_tsum (fun i => ?_)
      (i := n+1) (mul_lt_mul_of_pos_left (hr n) ht) (likelihood_sum hc hc' hf p).summable
    cases i with
    | zero => exact le_rfl
    | succ i => exact mul_le_mul_of_nonneg_left (hr i).le (hc.1 _)

/-- `lem:deconvolution` The full observation law determines the complete cycle kernel. -/
theorem identify_cycle (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (hb : valid b) (hc' : valid c) (he : validEmissions e) (hf : validEmissions f)
    (h : sameObservations count b c e f) :
    cycleWeight b e = cycleWeight c f := by
  funext p
  suffices ∀ n : ℕ, ∀ p : WordPair σ, p.1.length+p.2.length = n →
      cycleWeight b e p = cycleWeight c f p from this _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    have h₁ (t : WordPair σ) (ht : smaller p t) := ih _ (lt_of_lt_of_eq ht hp) t rfl
    have h₂ := congrFun h p
    rcases lt_trichotomy (cycleWeight b e p) (cycleWeight c f p) with h|h|h
    · exact (h₂.not_lt (likelihood_order hc hcount hb hc' he hf
        (fun t ht => (h₁ t ht).le) h)).elim
    · exact h
    · exact (h₂.not_gt (likelihood_order hc hcount hc' hb hf he
        (fun t ht => (h₁ t ht).ge) h)).elim

theorem observed_lengths (hc : probabilityMass count) (hb : valid b) (hc' : valid c)
    (he : validEmissions e) (hf : validEmissions f) (h : sameObservations count b c e f) :
    sameLengthPgf count b c := by
  intro z hz w hw
  unfold sameObservations at h
  rw [←length_pgf count hc b hb e he z w hz hw,←length_pgf count hc c hc' f hf z w hz hw,
    observedPgf,observedPgf,h]
end OrientedBlocks
