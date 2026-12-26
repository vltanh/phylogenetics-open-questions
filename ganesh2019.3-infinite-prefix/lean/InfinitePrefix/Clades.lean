import InfinitePrefix.Words

noncomputable section

namespace InfinitePrefix
attribute [local instance] Classical.propDecidable
open Law
abbrev CladeData := ℕ → Word
abbrev QuadData := Fin 4 → CladeData

def joinData (h : ℕ) (a b : CladeData) : CladeData :=
  fun i => if i < 2^h then a i else b (i-2^h)

/-- A complete labelled binary clade; every edge applies the actual word transducer. -/
def clade (p s : ℝ) : ℕ → Word → Law CladeData
  | 0, w => .atom (fun _ => w)
  | h+1, w => bind (step p s w) fun u => bind (clade p s h u) fun a =>
      bind (step p s w) fun v => map (joinData h a) (clade p s h v)

def cladePotential (h r : ℕ) (a : CladeData) : ℝ :=
  ∑ i ∈ Finset.range (2^h), invPow r (a i).length

theorem cladePotential_nonneg (h r : ℕ) (a : CladeData) :
    0 ≤ cladePotential h r a := by
  exact Finset.sum_nonneg (fun i _ => invPow_nonneg r (a i).length)

theorem cladePotential_join (h r : ℕ) (a b : CladeData) :
    cladePotential (h+1) r (joinData h a b) =
      cladePotential h r a + cladePotential h r b := by
  unfold cladePotential
  have hn : 2^(h+1) = 2^h+2^h := by rw [pow_succ]; omega
  rw [hn, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [joinData, hi]
  · apply Finset.sum_congr rfl
    intro i hi
    have hge : ¬2^h+i < 2^h := by omega
    simp [joinData, hge]

theorem clade_valid (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : ℕ) (w : Word) : Valid (clade p s h w) := by
  induction h generalizing w with
  | zero => trivial
  | succ h ih =>
    apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 w)
    apply holds_all; intro u
    apply valid_bind _ _ (ih u)
    apply holds_all; intro a
    apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 w)
    exact holds_all _ (fun v => valid_map _ _ (ih v))

theorem clade_lengths (p s : ℝ) (h : ℕ) (w : Word) :
    Holds (clade p s h w) (fun a => ∀ i < 2^h, w.length ≤ (a i).length) := by
  induction h generalizing w with
  | zero => simp [clade, Holds]
  | succ h ih =>
    apply holds_bind
    apply holds_mono _ (step_lengths p s w); intro u hu
    apply holds_bind
    apply holds_mono _ (ih u); intro a ha
    apply holds_bind
    apply holds_mono _ (step_lengths p s w); intro v hv
    apply holds_map
    apply holds_mono _ (ih v); intro b hb
    intro i hi
    by_cases hii : i < 2^h
    · simpa [joinData, hii] using le_trans hu.1 (ha i hii)
    · have hir : i-2^h < 2^h := by
        have hn : 2^(h+1)=2^h+2^h := by rw [pow_succ]; omega
        omega
      simpa [joinData, hii] using le_trans hv.1 (hb (i-2^h) hir)

/-- The branching-potential bound includes the sum over all leaves. -/
theorem clade_inverse_moment (p s : ℝ) (r h : ℕ) (w : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w.length) :
    expect (clade p s h w) (cladePotential h r) ≤
      (2*contraction p r)^h * invPow r w.length := by
  induction h generalizing w with
  | zero => simp [clade, cladePotential, expect]
  | succ h ih =>
    have hC : 0 ≤ (2*contraction p r)^h := by
      exact pow_nonneg (mul_nonneg (by norm_num) (contraction_nonneg p r hp0 hp1)) h
    have hd := step_valid p s hp0 hp1 hs0 hs1 w
    have hstep : expect (step p s w) (fun u => expect (clade p s h u) (cladePotential h r)) ≤
        (2*contraction p r)^h * (contraction p r * invPow r w.length) := by
      calc
        _ ≤ expect (step p s w) (fun u => (2*contraction p r)^h * invPow r u.length) := by
          apply expect_mono _ hd
          apply holds_mono _ (step_lengths p s w)
          intro u hu
          exact ih u (lt_of_lt_of_le hw hu.1)
        _ = (2*contraction p r)^h * expect (step p s w) (fun u => invPow r u.length) :=
          expect_mul _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (step_inverse_moment p s r w hp0 hp1 hs0 hs1 hw) hC
    have he : expect (clade p s (h+1) w) (cladePotential (h+1) r) =
        2*expect (step p s w) (fun u => expect (clade p s h u) (cladePotential h r)) := by
      simp only [clade, expect_bind, expect_map, cladePotential_join,
        expect_add, expect_const]
      ring
    rw [he, pow_succ]
    nlinarith [hstep]

/-- Four independently evolved clades, in the fixed taxon-block order. -/
def fourClades (p s : ℝ) (h : ℕ) (u v w x : Word) : Law QuadData :=
  bind (clade p s h u) fun a => bind (clade p s h v) fun b =>
    bind (clade p s h w) fun c => map (fun d => ![a,b,c,d]) (clade p s h x)

def quadPotential (h r : ℕ) (a : QuadData) : ℝ :=
  cladePotential h r (a 0) + cladePotential h r (a 1) +
    cladePotential h r (a 2) + cladePotential h r (a 3)

theorem four_valid (p s : ℝ) (h : ℕ) (u v w x : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid (fourClades p s h u v w x) := by
  apply valid_bind _ _ (clade_valid p s hp0 hp1 hs0 hs1 h u)
  apply holds_all; intro a
  apply valid_bind _ _ (clade_valid p s hp0 hp1 hs0 hs1 h v)
  apply holds_all; intro b
  apply valid_bind _ _ (clade_valid p s hp0 hp1 hs0 hs1 h w)
  exact holds_all _ (fun c => valid_map _ _ (clade_valid p s hp0 hp1 hs0 hs1 h x))

theorem quadPotential_nonneg (h r : ℕ) (a : QuadData) : 0 ≤ quadPotential h r a := by
  exact add_nonneg (add_nonneg (add_nonneg (cladePotential_nonneg h r (a 0))
    (cladePotential_nonneg h r (a 1))) (cladePotential_nonneg h r (a 2)))
    (cladePotential_nonneg h r (a 3))

theorem quadPotential_ge (h r : ℕ) (a : QuadData) (j : Fin 4) (i : ℕ) (hi : i < 2^h) :
    invPow r (a j i).length ≤ quadPotential h r a := by
  have hh : invPow r (a j i).length ≤ cladePotential h r (a j) := by
    apply Finset.single_le_sum (fun q _ => invPow_nonneg r (a j q).length)
    exact Finset.mem_range.mpr hi
  have h0 := cladePotential_nonneg h r (a 0)
  have h1 := cladePotential_nonneg h r (a 1)
  have h2 := cladePotential_nonneg h r (a 2)
  have h3 := cladePotential_nonneg h r (a 3)
  fin_cases j <;> unfold quadPotential <;> norm_num at hh ⊢ <;> linarith

theorem four_inverse_moment (p s : ℝ) (r h : ℕ) (b : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    expect (fourClades p s h [b] [b] [b] [b]) (quadPotential h r) ≤
      4*(2*contraction p r)^h := by
  have hb := clade_inverse_moment p s r h [b] hp0 hp1 hs0 hs1 (by simp)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, invPow, Nat.cast_one,
    one_pow, inv_one, mul_one] at hb
  simp only [fourClades, expect_bind, expect_map, quadPotential,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, expect_add, expect_const]
  linarith

/-- Every descendant word in a one-site clade remains nonempty. -/
theorem four_nonempty (p s : ℝ) (h : ℕ) (b : Bool) :
    Holds (fourClades p s h [b] [b] [b] [b])
      (fun a => ∀ j (i : ℕ), i < 2^h → 0 < (a j i).length) := by
  apply holds_bind
  apply holds_mono _ (clade_lengths p s h [b]); intro a ha
  apply holds_bind
  apply holds_mono _ (clade_lengths p s h [b]); intro c hc
  apply holds_bind
  apply holds_mono _ (clade_lengths p s h [b]); intro d hd
  apply holds_map
  apply holds_mono _ (clade_lengths p s h [b]); intro e he
  intro j i hi
  fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · simpa using ha i hi
  · simpa using hc i hi
  · simpa using hd i hi
  · simpa using he i hi

def Good (h k : ℕ) (a : QuadData) : Prop :=
  ∀ j (i : ℕ), i < 2^h → k ≤ (a j i).length

/-- Markov/union bound derived pointwise, without independence across leaves. -/
theorem bad_pointwise (h k r : ℕ) (a : QuadData)
    (hne : ∀ j (i : ℕ), i < 2^h → 0 < (a j i).length) :
    (if Good h k a then (0:ℝ) else 1) ≤ (k:ℝ)^r * quadPotential h r a := by
  classical
  by_cases hg : Good h k a
  · simp only [hg, if_true]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (quadPotential_nonneg _ _ _)
  · simp only [hg, if_false]
    simp only [Good, not_forall, not_imp, not_le] at hg
    obtain ⟨j,i,hi,hik⟩ := hg
    have hm : (0:ℝ) < (a j i).length := by exact_mod_cast hne j i hi
    have hk : ((a j i).length:ℝ) ≤ k := by exact_mod_cast le_of_lt hik
    have hp := pow_le_pow_left₀ (le_of_lt hm) hk r
    have hpos : (0:ℝ) < ((a j i).length:ℝ)^r := pow_pos hm r
    have h1 : 1 ≤ (k:ℝ)^r * invPow r (a j i).length := by
      unfold invPow
      exact (le_mul_inv_iff₀ hpos).2 (by simpa using hp)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (quadPotential_ge h r a j i hi)
      (pow_nonneg (Nat.cast_nonneg _) _))

theorem four_bad_bound (p s : ℝ) (h k r : ℕ) (b : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    expect (fourClades p s h [b] [b] [b] [b])
      (fun a => if Good h k a then 0 else 1) ≤
      4*(k:ℝ)^r*(2*contraction p r)^h := by
  classical
  calc
    _ ≤ expect (fourClades p s h [b] [b] [b] [b])
        (fun a => (k:ℝ)^r*quadPotential h r a) := by
      apply expect_mono _ (four_valid p s h _ _ _ _ hp0 hp1 hs0 hs1)
      exact holds_mono _ (four_nonempty p s h b) (fun a ha => bad_pointwise h k r a ha)
    _ = (k:ℝ)^r * expect (fourClades p s h [b] [b] [b] [b]) (quadPotential h r) :=
      expect_mul _ _ _
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (four_inverse_moment p s r h b hp0 hp1 hs0 hs1)
        (pow_nonneg (Nat.cast_nonneg k) r)
      nlinarith

end InfinitePrefix
