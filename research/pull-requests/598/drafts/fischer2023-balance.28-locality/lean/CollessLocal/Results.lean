module
public import CollessLocal.Defs
public noncomputable section
namespace CollessLocal
open Finset
local attribute [instance] Classical.propDecidable

theorem comb_statistics (d i : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) :
    leaves (comb d i) = 1+i*(d-1) ∧
    size f (comb d i) = (leaves (comb d i):ℝ)*f 0 + (i:ℝ)*f d := by
  -- Induct over the distinguished child, separating index zero from the d-1 leaves.
  induction i with
  | zero => simp [comb, leaves, size]
  | succ i ih =>
    obtain ⟨hn,hs⟩ := ih
    have hd0 : 0 < d := by omega
    let j : Fin d := ⟨0,hd0⟩
    have htest (z : Fin d) : z.val = 0 ↔ z=j := by simp [j, Fin.ext_iff]
    simp [comb, leaves, size, htest, Finset.sum_ite, hn, hs, Nat.succ_mul]
    all_goals push_cast <;> try ring

theorem parent_defect (D : Dissim) (f : ℕ → ℝ) (r : ℕ) (i : Fin r)
    (s : Fin r → Tree) (t u : Tree) :
    defect D f (.wrap r i s .hole) t u =
      D (List.ofFn fun j => size f (Function.update s i u j)) -
      D (List.ofFn fun j => size f (Function.update s i t j)) := by
  classical
  have hsum (u : Tree) :
      (∑ j, score D f (Function.update s i u j)) =
      (∑ j ∈ (Finset.univ.erase i), score D f (s j)) + score D f u := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update, (Finset.mem_erase.mp hj).1]
    · simp
  simp only [defect, fill, score, hsum]
  ring

theorem duplicate_test (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hl : locality A D f) : homogeneous A f := by
  -- Choose an allowed r≥2. Compare a node with r copies of t against one with
  -- the first copy changed to u. Only the new root toll can be nonzero outside.
  sorry

theorem size_substitution (f : ℕ → ℝ) (ctx : Context) (t u : Tree)
    (h : size f t = size f u) : size f (fill ctx t) = size f (fill ctx u) := by
  induction ctx with
  | hole => exact h
  | wrap d i s inner ih =>
    simp only [fill, size]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j=i
    · subst j; simpa [Function.update] using ih
    · simp [Function.update, e]

theorem leaf_size_formula (A : Set ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ d ∈ A, f d = ((d:ℝ)-1)*c) (t : Tree) (ht : good A t) :
    size f t = (leaves t:ℝ)*f 0 + ((leaves t:ℝ)-1)*c := by
  induction t with
  | leaf => simp [size, leaves]
  | node d s ih =>
    obtain ⟨hd,hs⟩ := ht
    simp only [size, leaves, Nat.cast_sum, hf d hd]
    simp_rw [fun i => ih i (hs i)]
    simp [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

theorem homogeneous_local (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (hh : homogeneous A f) : locality A D f := by
  intro ctx t u hctx ht hu he
  have H := hh t u ht hu he
  induction ctx with
  | hole => simp [defect, fill]
  | wrap d i s inner ih =>
    have hsize := size_substitution f inner t u H
    have hvec : (fun j => size f (Function.update s i (fill inner t) j)) =
                (fun j => size f (Function.update s i (fill inner u) j)) := by
      funext j
      by_cases e : j=i
      · subst j; simpa using hsize
      · simp [Function.update, e]
    have hp := parent_defect D f d i s (fill inner t) (fill inner u)
    rw [hvec, sub_self] at hp
    have hi := ih hctx.2.2
    simp only [defect, fill] at hp hi ⊢
    linarith

theorem comb_ratio (A : Set ℕ) (f : ℕ → ℝ) (hh : homogeneous A f)
    (p q : ℕ) (hp : p ∈ A) (hq : q ∈ A) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    ((q:ℝ)-1)*f p = ((p:ℝ)-1)*f q := by
  have hg (d n : ℕ) (hd : d ∈ A) : good A (comb d n) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨hd, ?_⟩
      intro i
      split_ifs <;> first | exact ih | trivial
  have e₁ := comb_statistics p (q-1) hp2 f
  have e₂ := comb_statistics q (p-1) hq2 f
  have hn : leaves (comb p (q-1)) = leaves (comb q (p-1)) := by
    rw [e₁.1,e₂.1, Nat.mul_comm (q-1) (p-1)]
  have hs := hh _ _ (hg p _ hp) (hg q _ hq) hn
  rw [e₁.2,e₂.2,hn] at hs
  simp [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 1 ≤ q)] at hs
  linarith

theorem locality_iff (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hf : ∀ d, 0 ≤ f d) :
    locality A D f ↔ proportional A f := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := ha.1
    have hp2 := ha.2 p hp
    have hreal : (1:ℝ) < p := by exact_mod_cast (show 1<p by omega)
    have hpos : 0 < (p:ℝ)-1 := by linarith
    refine ⟨f p / ((p:ℝ)-1), div_nonneg (hf p) hpos.le, ?_⟩
    intro q hq
    have e := comb_ratio A f (duplicate_test A D f ha hd h) p q hp hq hp2 (ha.2 q hq)
    field_simp
    linarith
  · rintro ⟨c,_,hc⟩
    apply homogeneous_local
    intro t u ht hu he
    rw [leaf_size_formula A f c hc t ht, leaf_size_formula A f c hc u hu, he]

theorem graft_unsound (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) (hd : faithful D)
    (ha : degrees A) (hl : locality A D f) (p q : ℕ)
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : ¬ sound A D f := by
  -- The p-star over q-stars and the q-star over p-stars have pq leaves.
  -- Mix these non-isomorphic fully symmetric subtrees at a fresh p-ary root.
  sorry

theorem pure_arity (r : ℕ) (hr : 2 ≤ r) (D : Dissim) (hd : faithful D)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    locality {r} D f ∧ (sound {r} D f ↔ 0 < f 0 + f r / ((r:ℝ)-1)) := by
  -- Every r-ary size is affine in n. Equal-size symmetric children of positive
  -- slope are perfect of equal height. At slope zero all trees score zero.
  sorry

theorem first_bounds (D : Dissim) (hd : faithful D) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) (k : ℕ) (hk : firstMismatch f k) :
    (∀ n ≤ k, ¬hasViolation D f n) ∧ hasViolation D f (2*k) := by
  -- Every proper replacement in the lower range sees only proportional degrees.
  -- At 2k attach two copies of a k-star and replace one by a k-leaf binary comb.
  sorry

theorem first_standard (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (k : ℕ)
    (hk : firstMismatch f k) :
    ∀ D ∈ [mdm,sampleVar,sampleSD], hasViolation D f (k+1) ∧
      ∀ n < k+1, ¬hasViolation D f n := by
  -- Against a leaf sibling all three two-point tolls strictly increase above f(0).
  sorry

theorem first_discrete (k : ℕ) (hk : 3 ≤ k) :
    hasViolation discreteD (stepWeight k) (2*k) ∧
      ∀ n < 2*k, ¬hasViolation discreteD (stepWeight k) n := by
  -- A size-changing branch contains ≥k leaves. Every sibling then has <k leaves,
  -- so both old and new lists at that ancestor are nonconstant.
  sorry

theorem variance_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    sampleVar (List.ofFn (Function.update x i (x i+δ))) - sampleVar (List.ofFn x) =
    (2*δ*(x i - mean (List.ofFn x)))/((d:ℝ)-1) + δ^2/d := by
  -- Expand sum of squares around the new mean, which shifts by δ/d.
  sorry

theorem lipschitz_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    let a := List.ofFn x
    let b := List.ofFn (Function.update x i (x i+δ))
    |mdm b-mdm a| ≤ |δ|/d ∧ |sampleSD b-sampleSD a| ≤ |δ|/Real.sqrt d := by
  -- Minimize l1 deviations over the center; for SD use the centered Euclidean norm.
  sorry

theorem path_formula (r h : ℕ) (hr : 2 ≤ r) (f : ℕ → ℝ) (t u : Tree)
    (hx : f 0 ≤ size f t) (hδ : size f t ≤ size f u)
    (hα : 0 ≤ f r + ((r:ℝ)-1)*f 0) :
    let δ := size f u - size f t
    let α := f r + ((r:ℝ)-1)*f 0
    let ctx := path r (by omega) h
    defect mdm f ctx t u = h*δ/r ∧
      defect sampleSD f ctx t u = h*δ/Real.sqrt r ∧
      defect sampleVar f ctx t u =
        (h*(2*δ*(size f t-f 0)+δ^2)+α*δ*h*((h:ℝ)-1))/r := by
  -- Sum the one-outlier tolls at sizes x+jα, j=0,...,h-1.
  sorry

theorem growth_upper (A : Set ℕ) (ha : degrees A) (haFin : A.Finite)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (t u : Tree)
    (ht : good A t) (hu : good A u) (he : leaves t = leaves u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∀ x ∈ properDefects A mdm f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleSD f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleVar f t u n, x ≤ K*(n:ℝ)^2) := by
  -- At most n-1 ancestors, size O(n) for bounded weights, and a fixed size shift.
  sorry

end CollessLocal
