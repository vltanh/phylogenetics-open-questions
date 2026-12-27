import Mathlib

namespace BlobLikelihoodChallenge

open scoped BigOperators

abbrev State := Fin 4
abbrev Message := State → ℝ

noncomputable def finiteMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

noncomputable def envelope {ι α : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → α → ℝ) (a : α) : ℝ := finiteMax (fun i => g i a)

def contextScore {α : Type*} [Fintype α] (c f : α → ℝ) : ℝ :=
  ∑ a, c a * f a

noncomputable def exactScore {ι α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] (c : α → ℝ) (g : ι → α → ℝ) : ℝ :=
  finiteMax (fun i => contextScore c (g i))

noncomputable def relaxedScore {ι α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] (c : α → ℝ) (g : ι → α → ℝ) : ℝ :=
  contextScore c (envelope g)

/-- Jukes--Cantor transition with total substitution probability 3/8. -/
noncomputable def K (a b : State) : ℝ := if a = b then 5 / 8 else 1 / 8

/-- Instantaneous transfer, exactly as in the source model. -/
def identityChannel (a b : State) : ℝ := if a = b then 1 else 0

/-- `false` selects the vertical edge y -> h; `true` selects x -> h. -/
noncomputable def inheritance (s : Bool) : ℝ := if s then 14 / 39 else 25 / 39

/--
Actual ancestral-state sum on the three-leaf gall. Its arcs are
v->x, v->y, x->A, y->B, y->h, x->h, h->C. Observations are A=C=0, B=1.
All ordinary arcs use K. The transfer x->h uses identityChannel.
-/
noncomputable def gall (s : Bool) (v : State) : ℝ :=
  ∑ x : State, ∑ y : State, ∑ h : State,
    K v x * K v y * K x 0 * K y 1 *
      (if s then identityChannel x h else K y h) * K h 0

noncomputable def weightedGall (s : Bool) (v : State) : ℝ := inheritance s * gall s v

noncomputable def stem (f : Message) (a : State) : ℝ := ∑ b, K a b * f b

noncomputable def mean (f : Message) : ℝ := (∑ a, f a) / 4

noncomputable def localUpper (v : State) : ℝ := max (weightedGall false v) (weightedGall true v)

/-- Exact uniform multiplicative gap after one ordinary incoming edge. -/
noncomputable def amplification : ℝ := 8295 / 8176

/-- A full binary scaffold. Each bud is replaced by one copy of the gall. -/
inductive Scaffold where
  | bud : Scaffold
  | fork (left right : Scaffold) : Scaffold
  deriving DecidableEq, Repr

def Scaffold.buds : Scaffold → ℕ
  | .bud => 1
  | .fork l r => l.buds + r.buds

/-- A single fixed switching in every gall. -/
def Plan : Scaffold → Type
  | .bud => Bool
  | .fork l r => Plan l × Plan r

def defaultPlan : (t : Scaffold) → Plan t
  | .bud => false
  | .fork l r => (defaultPlan l, defaultPlan r)

instance planNonempty (t : Scaffold) : Nonempty (Plan t) := ⟨defaultPlan t⟩

instance planFintype : (t : Scaffold) → Fintype (Plan t)
  | .bud => inferInstanceAs (Fintype Bool)
  | .fork l r =>
      letI := planFintype l
      letI := planFintype r
      inferInstanceAs (Fintype (Plan l × Plan r))

/--
Message across an incoming ordinary edge. At the root this edge is virtual:
the uniform root distribution makes its removal leave `mean` unchanged.
-/
noncomputable def eval : (t : Scaffold) → Plan t → Message
  | .bud, s => stem (weightedGall s)
  | .fork l r, s => stem (fun a => eval l s.1 a * eval r s.2 a)

noncomputable def upper : Scaffold → Message
  | .bud => stem localUpper
  | .fork l r => stem (fun a => upper l a * upper r a)

noncomputable def best (t : Scaffold) : ℝ := finiteMax (fun s : Plan t => mean (eval t s))

/-- A scaffold with n+1 buds; for n>=1 its physical root is binary. -/
def comb : ℕ → Scaffold
  | 0 => .bud
  | n + 1 => .fork .bud (comb n)

/-- Feasible message table: choices are retained until after marginalization. -/
noncomputable def frontier : Scaffold → Finset Message
  | .bud => by
      classical
      exact {stem (weightedGall false), stem (weightedGall true)}
  | .fork l r => by
      classical
      exact ((frontier l).product (frontier r)).image
        (fun fg => stem (fun a => fg.1 a * fg.2 a))


open scoped BigOperators

theorem finiteMax_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (z : ℝ) (h : ∀ i, f i ≤ z) : finiteMax f ≤ z := by
  classical
  exact Finset.sup'_le _ _ (fun i _ => h i)

theorem le_finiteMax {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (i : ι) : f i ≤ finiteMax f := by
  classical
  exact Finset.le_sup' _ (Finset.mem_univ i)

theorem finiteMax_attained {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, finiteMax f = f i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty f
  exact ⟨i, hi⟩

theorem context_mono {α : Type*} [Fintype α] (c f g : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hfg : ∀ a, f a ≤ g a) :
    contextScore c f ≤ contextScore c g := by
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hc a))

/- BEGIN TARGET envelope_bound -/
theorem envelope_bound {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g ≤ relaxedScore c g := by
  apply finiteMax_le
  intro i
  exact context_mono c (g i) (envelope g) hc (fun a => le_finiteMax _ i)
/- END TARGET -/

/- BEGIN TARGET envelope_exact_iff -/
theorem envelope_exact_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g = relaxedScore c g ↔
      ∃ i, ∀ a, 0 < c a → g i a = envelope g a := by
  classical
  constructor
  · intro heq
    obtain ⟨i, hi⟩ := finiteMax_attained (fun i => contextScore c (g i))
    have hs : contextScore c (g i) = contextScore c (envelope g) := by
      exact hi.symm.trans heq
    refine ⟨i, ?_⟩
    intro a ha
    have hnonneg : ∀ b, 0 ≤ c b * (envelope g b - g i b) := by
      intro b
      exact mul_nonneg (hc b) (sub_nonneg.mpr (le_finiteMax _ i))
    have hzero : ∑ b, c b * (envelope g b - g i b) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hs.symm
    have hle : c a * (envelope g a - g i a) ≤ 0 := by
      calc
        c a * (envelope g a - g i a) ≤
            ∑ b, c b * (envelope g b - g i b) :=
          Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
        _ = 0 := hzero
    have he : c a * (envelope g a - g i a) = 0 := le_antisymm hle (hnonneg a)
    have hd : envelope g a - g i a = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt ha)
    exact (sub_eq_zero.mp hd).symm
  · rintro ⟨i, hi⟩
    apply le_antisymm (envelope_bound c g hc)
    have hs : contextScore c (envelope g) = contextScore c (g i) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : c a = 0
      · simp [ha]
      · have hpos : 0 < c a := lt_of_le_of_ne (hc a) (Ne.symm ha)
        rw [hi a hpos]
    calc
      relaxedScore c g = contextScore c (g i) := hs
      _ ≤ exactScore c g := le_finiteMax _ i
/- END TARGET -/

/- BEGIN TARGET universal_collapse_iff -/
theorem universal_collapse_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (g : ι → α → ℝ) :
    (∀ c : α → ℝ, (∀ a, 0 ≤ c a) → exactScore c g = relaxedScore c g) ↔
      ∃ i, ∀ a, g i a = envelope g a := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (envelope_exact_iff (fun _ : α => 1) g (by intro a; norm_num)).mp
      (h (fun _ => 1) (by intro a; norm_num))
    exact ⟨i, fun a => hi a (by norm_num)⟩
  · rintro ⟨i, hi⟩ c hc
    exact (envelope_exact_iff c g hc).mpr ⟨i, fun a _ => hi a⟩
/- END TARGET -/

/- BEGIN TARGET dominance_safe -/
theorem dominance_safe {α : Type*} [Fintype α] (c f g : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hfg : ∀ a, f a ≤ g a) :
    contextScore c f ≤ contextScore c g := by
  exact context_mono c f g hc hfg
/- END TARGET -/

/- BEGIN TARGET jc_gall_values -/
theorem jc_gall_values :
    (∀ a : State, weightedGall false a = ![1225, 825, 375, 375] a / 79872) ∧
    (∀ a : State, weightedGall true a = ![1344, 784, 336, 336] a / 79872) := by
  constructor <;> intro a <;> fin_cases a <;>
    norm_num [weightedGall, inheritance, gall, K, identityChannel, Fin.sum_univ_succ]
/- END TARGET -/

theorem weightedGall_nonneg (s : Bool) (a : State) : 0 ≤ weightedGall s a := by
  cases s
  · rw [jc_gall_values.1 a]
    fin_cases a <;> norm_num
  · rw [jc_gall_values.2 a]
    fin_cases a <;> norm_num

theorem weightedGall_pos (s : Bool) (a : State) : 0 < weightedGall s a := by
  cases s
  · rw [jc_gall_values.1 a]
    fin_cases a <;> norm_num
  · rw [jc_gall_values.2 a]
    fin_cases a <;> norm_num

theorem localUpper_values (a : State) :
    localUpper a = ![1344, 825, 375, 375] a / 79872 := by
  rw [localUpper, jc_gall_values.1 a, jc_gall_values.2 a]
  fin_cases a <;> norm_num

/- BEGIN TARGET jc_gall_gap -/
theorem jc_gall_gap :
    mean (weightedGall false) = 175 / 19968 ∧
    mean (weightedGall true) = 175 / 19968 ∧
    mean localUpper = 973 / 106496 ∧
    mean localUpper = (417 / 400) * mean (weightedGall false) := by
  simp only [mean, jc_gall_values.1, jc_gall_values.2, localUpper_values]
  norm_num [Fin.sum_univ_succ]
/- END TARGET -/

theorem K_nonneg (a b : State) : 0 ≤ K a b := by
  unfold K
  split <;> norm_num

theorem K_pos (a b : State) : 0 < K a b := by
  unfold K
  split <;> norm_num

theorem stem_nonneg (f : Message) (hf : ∀ a, 0 ≤ f a) (a : State) :
    0 ≤ stem f a := by
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (K_nonneg a b) (hf b))

theorem stem_pos (f : Message) (hf : ∀ a, 0 < f a) (a : State) :
    0 < stem f a := by
  have hp : 0 < K a 0 * f 0 := mul_pos (K_pos a 0) (hf 0)
  exact hp.trans_le (Finset.single_le_sum
    (fun b _ => mul_nonneg (K_nonneg a b) (le_of_lt (hf b))) (Finset.mem_univ 0))

theorem stem_mono (f g : Message) (h : ∀ a, f a ≤ g a) (a : State) :
    stem f a ≤ stem g a := by
  exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (K_nonneg a b))

theorem stem_scale (c : ℝ) (f : Message) (a : State) :
    stem (fun b => c * f b) a = c * stem f a := by
  simp only [stem, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/- BEGIN TARGET mean_stem -/
theorem mean_stem (f : Message) : mean (stem f) = mean f := by
  unfold mean stem
  simp only [Fin.sum_univ_succ]
  norm_num [K]
  ring
/- END TARGET -/

/- BEGIN TARGET jc_stem_factor -/
theorem jc_stem_factor :
    1 < amplification ∧
    (∀ s : Bool, ∀ a : State,
      amplification * stem (weightedGall s) a ≤ stem localUpper a) ∧
    amplification * stem (weightedGall true) 0 = stem localUpper 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [amplification]
  · intro s a
    cases s <;> fin_cases a <;>
      simp only [stem, jc_gall_values.1, jc_gall_values.2, localUpper_values] <;>
      norm_num [K, amplification, Fin.sum_univ_succ]
  · simp only [stem, jc_gall_values.2, localUpper_values]
    norm_num [K, amplification, Fin.sum_univ_succ]
/- END TARGET -/

theorem eval_nonneg (t : Scaffold) (s : Plan t) (a : State) : 0 ≤ eval t s a := by
  induction t generalizing a with
  | bud => exact stem_nonneg _ (weightedGall_nonneg s) a
  | fork l r hl hr =>
      exact stem_nonneg _ (fun b => mul_nonneg (hl s.1 b) (hr s.2 b)) a

theorem eval_pos (t : Scaffold) (s : Plan t) (a : State) : 0 < eval t s a := by
  induction t generalizing a with
  | bud => exact stem_pos _ (weightedGall_pos s) a
  | fork l r hl hr =>
      exact stem_pos _ (fun b => mul_pos (hl s.1 b) (hr s.2 b)) a

theorem mean_pos (f : Message) (hf : ∀ a, 0 < f a) : 0 < mean f := by
  apply div_pos
  · exact (hf 0).trans_le (Finset.single_le_sum (fun a _ => le_of_lt (hf a))
      (Finset.mem_univ 0))
  · norm_num

theorem upper_nonneg (t : Scaffold) (a : State) : 0 ≤ upper t a := by
  induction t generalizing a with
  | bud =>
      apply stem_nonneg
      intro b
      exact (weightedGall_nonneg false b).trans (le_max_left _ _)
  | fork l r hl hr =>
      exact stem_nonneg _ (fun b => mul_nonneg (hl b) (hr b)) a

/- BEGIN TARGET scaffold_amplification -/
theorem scaffold_amplification (t : Scaffold) :
    (∀ s : Plan t, ∀ a : State,
      amplification ^ t.buds * eval t s a ≤ upper t a) ∧
    amplification ^ t.buds * best t ≤ mean (upper t) := by
  have ha : 0 ≤ amplification := le_of_lt (lt_trans (by norm_num) jc_stem_factor.1)
  have hp : ∀ s : Plan t, ∀ a : State,
      amplification ^ t.buds * eval t s a ≤ upper t a := by
    induction t with
    | bud => simpa only [Scaffold.buds, pow_one, eval, upper, Plan] using jc_stem_factor.2.1
    | fork l r hl hr =>
        intro s a
        have hmul : ∀ b,
            amplification ^ (l.buds + r.buds) * (eval l s.1 b * eval r s.2 b) ≤
              upper l b * upper r b := by
          intro b
          have h := mul_le_mul (hl s.1 b) (hr s.2 b)
            (mul_nonneg (pow_nonneg ha _) (eval_nonneg r s.2 b)) (upper_nonneg l b)
          calc
            amplification ^ (l.buds + r.buds) * (eval l s.1 b * eval r s.2 b) =
                (amplification ^ l.buds * eval l s.1 b) *
                  (amplification ^ r.buds * eval r s.2 b) := by rw [pow_add]; ring
            _ ≤ upper l b * upper r b := h
        simpa only [Scaffold.buds, eval, upper, stem_scale] using
          stem_mono _ _ hmul a
  refine ⟨hp, ?_⟩
  obtain ⟨s, hs⟩ := finiteMax_attained (fun s : Plan t => mean (eval t s))
  change amplification ^ t.buds * finiteMax (fun s : Plan t => mean (eval t s)) ≤ _
  rw [hs]
  unfold mean
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hp s a)) (by norm_num)
/- END TARGET -/

/- BEGIN TARGET scaffold_ratio -/
theorem scaffold_ratio (t : Scaffold) :
    0 < best t ∧ amplification ^ t.buds ≤ mean (upper t) / best t := by
  have hb : 0 < best t := (mean_pos _ (eval_pos t (defaultPlan t))).trans_le
    (le_finiteMax (fun s : Plan t => mean (eval t s)) (defaultPlan t))
  exact ⟨hb, (le_div_iff₀ hb).mpr (scaffold_amplification t).2⟩
/- END TARGET -/

/- BEGIN TARGET arbitrary_size -/
theorem arbitrary_size (n : ℕ) :
    (comb n).buds = n + 1 ∧
    amplification ^ (n + 1) * best (comb n) ≤ mean (upper (comb n)) := by
  have h : (comb n).buds = n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [comb, Scaffold.buds, ih, Nat.add_comm, Nat.add_left_comm]
  exact ⟨h, by simpa only [h] using (scaffold_amplification (comb n)).2⟩
/- END TARGET -/

/- BEGIN TARGET frontier_exact -/
theorem frontier_exact (t : Scaffold) (f : Message) :
    f ∈ frontier t ↔ ∃ s : Plan t, eval t s = f := by
  classical
  induction t generalizing f with
  | bud =>
      constructor
      · intro hf
        simp only [frontier, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with hf | hf
        · exact ⟨false, hf.symm⟩
        · exact ⟨true, hf.symm⟩
      · rintro ⟨s, hs⟩
        rw [← hs]
        cases s <;> simp [frontier, eval]
  | fork l r hl hr =>
      constructor
      · intro hf
        obtain ⟨⟨g, h⟩, hgh, heq⟩ := Finset.mem_image.mp hf
        obtain ⟨hg, hh⟩ := Finset.mem_product.mp hgh
        obtain ⟨p, hp⟩ := (hl g).mp hg
        obtain ⟨q, hq⟩ := (hr h).mp hh
        exact ⟨(p, q), by simpa only [eval, hp, hq] using heq⟩
      · rintro ⟨⟨p, q⟩, hpq⟩
        apply Finset.mem_image.mpr
        refine ⟨(eval l p, eval r q), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨(hl _).mpr ⟨p, rfl⟩, (hr _).mpr ⟨q, rfl⟩⟩
        · exact hpq
/- END TARGET -/

theorem frontier_nonempty (t : Scaffold) : (frontier t).Nonempty := by
  exact ⟨eval t (defaultPlan t), (frontier_exact t _).mpr ⟨defaultPlan t, rfl⟩⟩

/- BEGIN TARGET frontier_best -/
theorem frontier_best (t : Scaffold) (h : (frontier t).Nonempty) :
    (frontier t).sup' h mean = best t := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro f hf
    obtain ⟨s, hs⟩ := (frontier_exact t f).mp hf
    rw [← hs]
    exact le_finiteMax _ s
  · apply finiteMax_le
    intro s
    exact Finset.le_sup' mean ((frontier_exact t _).mpr ⟨s, rfl⟩)
/- END TARGET -/

end BlobLikelihoodChallenge
