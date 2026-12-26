module

public import SilentCodonRates.Defs

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise
open MeasureTheory

namespace SilentCodonRates

private theorem translate_block_code (c : Codon) :
    translateRaw (blockCode c) = translateRaw c.val := by
  rcases c with ⟨⟨⟨a,b⟩,x⟩, _⟩
  cases x <;> cases a <;> cases b <;> rfl

private theorem translation_of_block_eq {c d : Codon} (h : block c = block d) :
    translate c = translate d := by
  have he : blockCode c = blockCode d := congrArg Subtype.val h
  unfold translate
  rw [← translate_block_code c, ← translate_block_code d, he]

private theorem hamming_refl (c : Codon) : hamming c c = 0 := by
  simp [hamming]

private theorem hamming_symm (c d : Codon) : hamming c d = hamming d c := by
  simp only [hamming, @eq_comm Base d.val.1.1 c.val.1.1,
    @eq_comm Base d.val.1.2 c.val.1.2, @eq_comm Base d.val.2 c.val.2]

private theorem offRate_symm (r : Prefix → ℝ) (c d : Codon) :
    offRate r c d = offRate r d c := by
  by_cases hh : hamming c d = 1
  · have hh' : hamming d c = 1 := (hamming_symm d c).trans hh
    unfold offRate
    rw [ite_eq_left hh, ite_eq_left hh']
    by_cases h : block c = block d
    · have he : c.val.1 = d.val.1 := congrArg (fun b : Block => b.val.1) h
      rw [ite_eq_left h, ite_eq_left h.symm, he]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · have hh' : hamming d c ≠ 1 := fun he => hh ((hamming_symm c d).trans he)
    simp only [offRate, hh, hh', ite_false]

private def thirdT (a b : Base) : Codon :=
  ⟨((a,b), .T), by cases a <;> cases b <;> decide⟩

private theorem graph_connected (c d : Codon) :
    Relation.ReflTransGen (fun a b : Codon => hamming a b = 1) c d := by
  let a := thirdT c.val.1.1 c.val.1.2
  let b := thirdT d.val.1.1 c.val.1.2
  let e := thirdT d.val.1.1 d.val.1.2
  apply Relation.ReflTransGen.trans (b := a)
  · by_cases h : c.val.2 = .T
    · have hc : c = a := Subtype.ext (Prod.ext (Prod.eta _) h)
      rw [hc]
    · exact .single (by simp [a, thirdT, hamming, h])
  apply Relation.ReflTransGen.trans (b := b)
  · by_cases h : c.val.1.1 = d.val.1.1
    · have heq : a = b := Subtype.ext (by simp [a,b,thirdT,h])
      rw [heq]
    · exact .single (by simp [a,b,thirdT,hamming,h])
  apply Relation.ReflTransGen.trans (b := e)
  · by_cases h : c.val.1.2 = d.val.1.2
    · have heq : b = e := Subtype.ext (by simp [b,e,thirdT,h])
      rw [heq]
    · exact .single (by simp [b,e,thirdT,hamming,h])
  · by_cases h : d.val.2 = .T
    · have heq : d = e := Subtype.ext (Prod.ext (Prod.eta _) h)
      rw [heq]
    · exact .single (by simp [e,thirdT,hamming,Ne.symm h])

private theorem generator_row_sum (r : Prefix → ℝ) (c : Codon) :
    ∑ d, generator r c d = 0 := by
  have heq (d : Codon) : generator r c d =
      offRate r c d - (if c = d then (∑ a, offRate r c a) else 0) := by
    by_cases h : c = d
    · subst d
      simp [generator, offRate, hamming_refl]
    · simp [generator, h]
  simp only [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sub_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem standard_partitions :
    Fintype.card Codon = 61 ∧ Fintype.card Block = 45 ∧
      (∀ c d : Codon, block c = block d → translate c = translate d) := by
  exact ⟨by decide, by decide, fun _ _ => translation_of_block_eq⟩

theorem reversible_single_nucleotide_generator
    (r : Prefix → ℝ) (hr : ∀ u, 0 < r u) :
    Probability uniform ∧
      (∀ c, ∑ d, generator r c d = 0) ∧
      (∀ c d, c ≠ d → (0 < generator r c d ↔ hamming c d = 1)) ∧
      (∀ c d, c ≠ d → 0 ≤ generator r c d) ∧
      (∀ c d, uniform c * generator r c d = uniform d * generator r d c) ∧
      (∀ c d : Codon, Relation.ReflTransGen (fun a b : Codon => hamming a b = 1) c d) := by
  have hpos (c d : Codon) (hne : c ≠ d) :
      (0 < generator r c d ↔ hamming c d = 1) ∧ 0 ≤ generator r c d := by
    simp only [generator, hne, ite_false, offRate]
    split
    · next h =>
      split
      · exact ⟨⟨fun _ => h, fun _ => hr _⟩, le_of_lt (hr _)⟩
      · norm_num [h]
    · next h => simp [h]
  refine ⟨⟨fun _ => by norm_num [uniform], ?_⟩, generator_row_sum r,
    fun c d h => (hpos c d h).1, fun c d h => (hpos c d h).2, ?_, graph_connected⟩
  · have hc : Fintype.card Codon = 61 := standard_partitions.1
    simp [uniform, hc]
  · intro c d
    by_cases h : c = d
    · subst d
      rfl
    · simp [uniform, generator, h, Ne.symm h, offRate_symm r c d]

theorem nonsynonymous_rates_fixed (r s : Prefix → ℝ)
    (c d : Codon) (h : translate c ≠ translate d) :
    generator r c d = generator s c d := by
  have hne : c ≠ d := fun he => h (congrArg translate he)
  have hblock : block c ≠ block d := fun he => h (translation_of_block_eq he)
  simp [generator, offRate, hne, hblock]

private def swapBase : Base → Base
  | .T => .C
  | .C => .T
  | .A => .A
  | .G => .G

private theorem swapBase_twice (a : Base) : swapBase (swapBase a) = a := by
  cases a <;> rfl

private theorem swapRaw_translation (p : Prefix) (a : Base) :
    translateRaw (p, swapBase a) = translateRaw (p,a) := by
  rcases p with ⟨u,v⟩
  cases a <;> cases u <;> cases v <;> rfl

private def swapCodon (c : Codon) : Codon :=
  ⟨(c.val.1, swapBase c.val.2), by rw [swapRaw_translation]; exact c.property⟩

private theorem swapCodon_twice (c : Codon) : swapCodon (swapCodon c) = c :=
  Subtype.ext (Prod.ext rfl (swapBase_twice c.val.2))

private def codonSwap : Codon ≃ Codon where
  toFun := swapCodon
  invFun := swapCodon
  left_inv := swapCodon_twice
  right_inv := swapCodon_twice

private theorem block_swap (c : Codon) : block (swapCodon c) = block c := by
  apply Subtype.ext
  rcases c with ⟨⟨p,x⟩, _⟩
  cases x <;> rfl

private theorem block_eq_cases {c d : Codon} (h : block c = block d) :
    c = d ∨ swapCodon c = d := by
  rcases c with ⟨⟨p,x⟩,hc⟩
  rcases d with ⟨⟨q,y⟩,hd⟩
  have hp : p = q := congrArg (fun b : Block => b.val.1) h
  subst q
  have ha : (if pyrimidine x then Base.T else x) = (if pyrimidine y then Base.T else y) :=
    congrArg (fun b : Block => b.val.2) h
  cases x <;> cases y <;> simp [pyrimidine] at ha
  all_goals first | exact Or.inl rfl | exact Or.inr (Subtype.ext rfl)

private theorem hamming_swap (c d : Codon) :
    hamming (swapCodon c) (swapCodon d) = hamming c d := by
  have he : swapBase c.val.2 = swapBase d.val.2 ↔ c.val.2 = d.val.2 := by
    constructor
    · intro h
      simpa only [swapBase_twice] using congrArg swapBase h
    · exact congrArg swapBase
  by_cases h₁ : c.val.1.1 = d.val.1.1 <;> by_cases h₂ : c.val.1.2 = d.val.1.2 <;>
    by_cases h₃ : c.val.2 = d.val.2 <;> simp [hamming, swapCodon, h₁, h₂, h₃, he]

private noncomputable def blockIncrement (c : Codon) (b : Block) (d : Codon) : ℝ :=
  if hamming c d = 1 ∧ block d ≠ block c then
    (if block d = b then 1 else 0) - (if block c = b then 1 else 0)
  else 0

private theorem aggregate_generator (r : Prefix → ℝ) (c : Codon) (b : Block) :
    (generator r * indicator) c b = ∑ d, blockIncrement c b d := by
  have hgen (d : Codon) : generator r c d =
      offRate r c d - (if c = d then (∑ a, offRate r c a) else 0) := by
    by_cases h : c = d
    · subst d
      simp [generator, offRate, hamming_refl]
    · simp [generator, h]
  rw [Matrix.mul_apply]
  simp only [hgen, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hblock : block d = block c
  · simp [blockIncrement, indicator, hblock]
  · have hblock' := Ne.symm hblock
    by_cases hh : hamming c d = 1
    · simp [blockIncrement, offRate, indicator, hblock, hblock', hh]
    · simp [blockIncrement, offRate, hh]

private theorem aggregate_block_eq {c d : Codon} (h : block c = block d) (b : Block) :
    ∑ e, blockIncrement c b e = ∑ e, blockIncrement d b e := by
  rcases block_eq_cases h with he | he
  · rw [he]
  · subst d
    rw [← Equiv.sum_comp codonSwap (blockIncrement (swapCodon c) b)]
    apply Finset.sum_congr rfl
    intro e _
    change blockIncrement c b e = blockIncrement (swapCodon c) b (swapCodon e)
    simp [blockIncrement, hamming_swap, block_swap]

private theorem block_surjective : Function.Surjective block := by
  intro b
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp b.property
  exact ⟨c, Subtype.ext hc⟩

private theorem matrix_generator_quotient :
    ∃ R : Matrix Block Block ℝ, ∀ r, generator r * indicator = indicator * R := by
  let representative (b : Block) := Classical.choose (block_surjective b)
  have hr (b : Block) : block (representative b) = b := Classical.choose_spec (block_surjective b)
  let R : Matrix Block Block ℝ := fun a b => ∑ d, blockIncrement (representative a) b d
  have h (r : Prefix → ℝ) : generator r * indicator = indicator * R := by
    ext c b
    rw [aggregate_generator, Matrix.mul_apply]
    simp only [indicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact aggregate_block_eq (hr (block c)).symm b
  exact ⟨R, h⟩

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem transition_summable {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t : ℝ) :
    Summable fun n : ℕ => (t ^ n / (n.factorial : ℝ)) • Q ^ n := by
  simpa only [smul_pow, smul_smul, div_eq_mul_inv, mul_comm] using
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • Q)

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
private theorem transition_intertwines {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (S : Matrix ι κ ℝ)
    (hQR : Q * S = S * R) (t : ℝ) : transition Q t * S = S * transition R t := by
  have hp (k : ℕ) : Q ^ k * S = S * R ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hQR,
          Matrix.mul_assoc, pow_succ']
  let right := LinearMap.toContinuousLinearMap (mulRightLinearMap ι ℝ S)
  let left := LinearMap.toContinuousLinearMap (mulLeftLinearMap κ ℝ S)
  change right (transition Q t) = left (transition R t)
  unfold transition
  rw [right.map_tsum (transition_summable Q t), left.map_tsum (transition_summable R t)]
  apply tsum_congr
  intro k
  change (((t ^ k / (k.factorial : ℝ)) • Q ^ k) * S) =
    S * ((t ^ k / (k.factorial : ℝ)) • R ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hp k]

theorem common_quotient :
    ∃ R : Matrix Block Block ℝ,
      (∀ r, generator r * indicator = indicator * R) ∧
      (∀ r t, transition (generator r) t * indicator = indicator * transition R t) := by
  obtain ⟨R, h⟩ := matrix_generator_quotient
  exact ⟨R, h, fun r => transition_intertwines (generator r) R indicator (h r)⟩

private theorem lift_block_vec (v : Block → ℝ) (c : Codon) :
    indicator.mulVec v c = v (block c) := by
  simp [Matrix.mulVec, dotProduct, indicator]

private theorem sum_child_lift
    (P : Matrix Codon Codon ℝ) (R : Matrix Block Block ℝ)
    (hP : P * indicator = indicator * R)
    (f : Codon → ℝ) (v : Block → ℝ) (hf : ∀ c, f c = v (block c)) (c : Codon) :
    (∑ d, P c d * f d) = ∑ b, R (block c) b * v b := by
  have hlift : f = indicator.mulVec v := by
    funext d
    exact (hf d).trans (lift_block_vec v d).symm
  change P.mulVec f c = R.mulVec v (block c)
  rw [hlift, Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, lift_block_vec]

mutual
  private noncomputable def quotientNode (R : Matrix Block Block ℝ) :
      ObservedTree → Block → ℝ
    | .leaf a, b => if translate (Classical.choose (block_surjective b)) = a then 1 else 0
    | .internal children, b => quotientForest R children b
  private noncomputable def quotientForest (R : Matrix Block Block ℝ) :
      ChildForest → Block → ℝ
    | .nil, _ => 1
    | .cons _ time child siblings, b =>
        (∑ d, transition R (time : ℝ) b d * quotientNode R child d) *
          quotientForest R siblings b
end

mutual
  private theorem node_lifts (R : Matrix Block Block ℝ) (rates : ℕ → Prefix → ℝ)
      (h : ∀ e t, transition (generator (rates e)) t * indicator = indicator * transition R t)
      (tree : ObservedTree) (c : Codon) :
      nodeLikelihood rates tree c = quotientNode R tree (block c) := by
    cases tree with
    | leaf a =>
        have hblock := Classical.choose_spec (block_surjective (block c))
        simp only [nodeLikelihood, quotientNode, translation_of_block_eq hblock]
    | internal kids =>
        exact forest_lifts R rates h kids c
  private theorem forest_lifts (R : Matrix Block Block ℝ) (rates : ℕ → Prefix → ℝ)
      (h : ∀ e t, transition (generator (rates e)) t * indicator = indicator * transition R t)
      (kids : ChildForest) (c : Codon) :
      forestLikelihood rates kids c = quotientForest R kids (block c) := by
    cases kids with
    | nil => rfl
    | cons e t child siblings =>
        simp only [forestLikelihood, quotientForest]
        rw [forest_lifts R rates h siblings c, sum_child_lift _ _ (h e t) _ _
          (node_lifts R rates h child) c]
end

theorem protein_pattern_law (r s : ℕ → Prefix → ℝ) (root : Codon → ℝ)
    (_hr : ∀ e u, 0 < r e u) (_hs : ∀ e u, 0 < s e u)
    (_hroot : Probability root) (tree : ObservedTree) :
    patternLikelihood r root tree = patternLikelihood s root tree := by
  obtain ⟨R, _, h⟩ := common_quotient
  unfold patternLikelihood
  apply Finset.sum_congr rfl
  intro c _
  rw [node_lifts R r (fun e => h (r e)), node_lifts R s (fun e => h (s e))]

private def constantEdge (c d : Codon) : ℕ :=
  if hamming c d = 1 ∧ block c ≠ block d then 1 else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem constant_edge_count : (∑ c : Codon, ∑ d : Codon, constantEdge c d) = 494 := by
  decide

private theorem hamming_swap_self (c : Codon) :
    hamming c (swapCodon c) = if pyrimidine c.val.2 then 1 else 0 := by
  rcases c with ⟨⟨⟨a,b⟩,x⟩,hc⟩
  cases x <;> simp [hamming, swapCodon, swapBase, pyrimidine]

private theorem variable_edge (c d : Codon) :
    (hamming c d = 1 ∧ block c = block d) ↔ d = swapCodon c ∧ pyrimidine c.val.2 = true := by
  constructor
  · intro ⟨hh, hb⟩
    rcases block_eq_cases hb with he | he
    · subst d
      simp [hamming_refl] at hh
    · subst d
      rw [hamming_swap_self] at hh
      exact ⟨rfl, by simpa using hh⟩
  · rintro ⟨rfl, hh⟩
    exact ⟨by simp [hamming_swap_self, hh], (block_swap c).symm⟩

private theorem rate_decomposition (r : Prefix → ℝ) (c d : Codon) :
    offRate r c d = (constantEdge c d : ℝ) +
      (if pyrimidine c.val.2 then if d = swapCodon c then r c.val.1 else 0 else 0) := by
  by_cases h : hamming c d = 1 ∧ block c = block d
  · obtain ⟨he, hp⟩ := (variable_edge c d).mp h
    subst d
    simp [constantEdge, offRate, hamming_swap_self, block_swap, hp]
  · have hv := mt (variable_edge c d).mpr h
    by_cases hh : hamming c d = 1
    · have hb : block c ≠ block d := fun he => h ⟨hh, he⟩
      by_cases hp : pyrimidine c.val.2 = true
      · have he : d ≠ swapCodon c := fun he => hv ⟨he,hp⟩
        simp [constantEdge, offRate, hh, hb, he, hp]
      · simp [constantEdge, offRate, hh, hb, hp]
    · by_cases hp : pyrimidine c.val.2 = true
      · have he : d ≠ swapCodon c := fun he => hv ⟨he,hp⟩
        simp [constantEdge, offRate, hh, he, hp]
      · simp [constantEdge, offRate, hh, hp]

private theorem pyrimidine_prefix_count (u : Prefix) :
    (Finset.univ.filter fun c : Codon =>
        c.val.1 = u ∧ pyrimidine c.val.2 = true).card = 2 := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem variable_rate_sum (r : Prefix → ℝ) :
    (∑ c : Codon, if pyrimidine c.val.2 then r c.val.1 else 0) = 2 * ∑ u, r u := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c : Codon => c.val.1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_filter, Finset.filter_filter]
  have heq : ∀ c ∈ (Finset.univ.filter fun c : Codon =>
        c.val.1 = u ∧ pyrimidine c.val.2 = true), r c.val.1 = r u := by
    intro c hc
    exact congrArg r ((Finset.mem_filter.mp hc).2.1)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, pyrimidine_prefix_count, two_nsmul, two_mul]

private theorem stationary_exit_rate (r : Prefix → ℝ) :
    (∑ c, uniform c * ∑ d, offRate r c d) = (2 / 61) * (247 + ∑ u, r u) := by
  have hconst : (∑ c : Codon, ∑ d : Codon, (constantEdge c d : ℝ)) = 494 := by
    exact_mod_cast constant_edge_count
  have hs (c : Codon) :
      (∑ d : Codon, if pyrimidine c.val.2 then if d = swapCodon c then r c.val.1 else 0 else 0) =
        if pyrimidine c.val.2 then r c.val.1 else 0 := by
    by_cases h : pyrimidine c.val.2 = true <;> simp [h]
  simp only [uniform, rate_decomposition, Finset.sum_add_distrib, hs, ← Finset.mul_sum,
    hconst, variable_rate_sum]
  ring

private theorem transition_as_exp {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t : ℝ) :
    transition Q t = NormedSpace.exp (t • Q) := by
  simp only [transition, NormedSpace.exp_eq_tsum ℝ, smul_pow, smul_smul,
    div_eq_mul_inv, mul_comm]

private theorem transition_zero (t : ℝ) : transition (0 : Matrix Unit Unit ℝ) t = 1 := by
  rw [transition_as_exp, smul_zero, NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem transition_continuous (Q : Matrix Codon Codon ℝ) :
    Continuous (transition Q) := by
  change Continuous fun t : ℝ => transition Q t
  simp_rw [transition_as_exp]
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
theorem stationary_expected_count (r : Prefix → ℝ) (_hr : ∀ u, 0 < r u)
    (t : ℝ) (_ht : 0 ≤ t) :
    meanCount (generator r) uniform t = (2 * t / 61) * (247 + ∑ u, r u) := by
  let Q := generator r
  let u : Matrix Unit Codon ℝ := fun _ c => uniform c
  let o : Matrix Codon Unit ℝ := fun _ _ => 1
  have hQo : Q * o = o * (0 : Matrix Unit Unit ℝ) := by
    ext c e
    rw [Matrix.mul_zero, Matrix.mul_apply]
    change ∑ d, generator r c d * 1 = 0
    simp only [mul_one, generator_row_sum]
  have hUQ : (0 : Matrix Unit Unit ℝ) * u = u * Q := by
    ext e c
    rw [Matrix.zero_mul, Matrix.mul_apply]
    change 0 = ∑ d, u e d * Q d c
    have hu (d : Codon) : u e d * Q d c = (1 / 61) * Q c d := by
      change (1 / 61) * generator r d c = (1 / 61) * generator r c d
      by_cases h : c = d
      · subst d
        rfl
      · simp only [generator, h, Ne.symm h, ite_false, offRate_symm r d c]
    simp only [hu, ← Finset.mul_sum, Q, generator_row_sum, mul_zero]
  have hrow (s : ℝ) : transition Q s * o = o :=
    (transition_intertwines Q _ o hQo s).trans (by rw [transition_zero, Matrix.mul_one])
  have hcol (s : ℝ) : u * transition Q s = u :=
    (transition_intertwines _ Q u hUQ s).symm.trans (by rw [transition_zero, Matrix.one_mul])
  let L := LinearMap.toContinuousLinearMap
    ((mulRightLinearMap Unit ℝ o).comp (mulLeftLinearMap Codon ℝ u))
  let integrand (s : ℝ) : Matrix Codon Codon ℝ :=
    transition Q s * jumpRates Q * transition Q (t - s)
  have hcont : Continuous integrand := by
    have h₁ := transition_continuous Q
    have h₂ := h₁.comp (continuous_const.sub continuous_id : Continuous fun s : ℝ => t - s)
    exact (h₁.matrix_mul continuous_const).matrix_mul h₂
  have hL (s : ℝ) : L (integrand s) = u * jumpRates Q * o := by
    change (u * (transition Q s * jumpRates Q * transition Q (t - s))) * o = _
    calc
      _ = ((u * transition Q s) * jumpRates Q) * (transition Q (t - s) * o) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcol, hrow]
  have hcollapse (A : Matrix Codon Codon ℝ) :
      (L A) () () = ∑ c, ∑ d, uniform c * A c d := by
    change (u * A * o) () () = _
    rw [Matrix.mul_apply]
    change (∑ d, (u * A) () d * 1) = _
    simp only [mul_one]
    simp_rw [Matrix.mul_apply]
    exact Finset.sum_comm
  have hjump (c d : Codon) : jumpRates Q c d = offRate r c d := by
    by_cases h : c = d
    · subst d
      simp [jumpRates, offRate, hamming_refl]
    · simp [jumpRates, Q, generator, h]
  have htotal : (L (jumpRates Q)) () () = (2 / 61) * (247 + ∑ w, r w) := by
    rw [hcollapse]
    simp only [hjump, ← Finset.mul_sum]
    exact stationary_exit_rate r
  unfold meanCount
  rw [← hcollapse]
  change (L (∫ s in (0 : ℝ)..t, integrand s)) () () = _
  rw [← L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)]
  simp only [show (fun s => L (integrand s)) = fun _ => u * jumpRates Q * o from funext hL,
    intervalIntegral.integral_const, sub_zero]
  change t * (L (jumpRates Q)) () () = _
  rw [htotal]
  ring

private theorem stationary_count_range (t : ℝ) (ht : 0 < t) (y : ℝ) :
    (∃ r : Prefix → ℝ, (∀ u, 0 < r u) ∧
      t * (∑ c, uniform c * ∑ d, offRate r c d) = y) ↔ 494 * t / 61 < y := by
  constructor
  · rintro ⟨r, hr, hy⟩
    rw [stationary_exit_rate] at hy
    have hsum : 0 < ∑ u, r u := Finset.sum_pos (fun u _ => hr u)
      ⟨(.T,.T), Finset.mem_univ _⟩
    calc
      494 * t / 61 = t * (2 / 61 * 247) := by ring
      _ < t * (2 / 61 * (247 + ∑ u, r u)) := by gcongr; linarith
      _ = y := hy
  · intro hy
    let rate := (61 * y / (2 * t) - 247) / 16
    have ht' : 0 < 2 * t := by positivity
    have hpos : 0 < rate := by
      dsimp [rate]
      apply div_pos _ (by norm_num)
      have hh : 247 < 61 * y / (2 * t) := (lt_div_iff₀ ht').2 (by linarith)
      linarith
    refine ⟨fun _ => rate, fun _ => hpos, ?_⟩
    rw [stationary_exit_rate]
    have hcard : Fintype.card Prefix = 16 := by decide
    simp [hcard, rate]
    field_simp
    ring

theorem stationary_expected_count_range (t : ℝ) (ht : 0 < t) (y : ℝ) :
    (∃ r : Prefix → ℝ, (∀ u, 0 < r u) ∧ meanCount (generator r) uniform t = y) ↔
      494 * t / 61 < y := by
  rw [← stationary_count_range t ht y]
  have hmean (r : Prefix → ℝ) (hr : ∀ u, 0 < r u) :
      meanCount (generator r) uniform t = t * (∑ c, uniform c * ∑ d, offRate r c d) := by
    rw [stationary_expected_count r hr t ht.le, stationary_exit_rate]
    ring
  constructor
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, hr, (hmean r hr).symm.trans hy⟩
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, hr, (hmean r hr).trans hy⟩

theorem calibrated_histogram_correction (n : ℕ) (p m : Fin 4 → ℝ) (h : Fin 4 → ℕ)
    (hp : Probability p) (hzero : ∀ k, p k = 0 → m k = 0)
    (hobserved : 0 < histMass n p h) :
    histFirstMoment n p m h / histMass n p h =
      ∑ k ∈ Finset.univ.filter (fun k => 0 < p k), (h k : ℝ) * (m k / p k) := by
  classical
  let score (k : Fin 4) := if 0 < p k then m k / p k else 0
  have hscore (k : Fin 4) : m k = score k * p k := by
    by_cases hk : 0 < p k
    · simp [score, hk, ne_of_gt hk]
    · have hz : p k = 0 := le_antisymm (le_of_not_gt hk) (hp.1 k)
      simp [hzero k hz, hz]
  have hgroup (f : Fin n → Fin 4) :
      ∑ i, score (f i) = ∑ k, (histogram f k : ℝ) * score k := by
    rw [← Finset.sum_fiberwise Finset.univ f (fun i => score (f i))]
    apply Finset.sum_congr rfl
    intro k _
    unfold histogram
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun i hi => congrArg score (Finset.mem_filter.mp hi).2)
  have hproduct (f : Fin n → Fin 4) :
      ∑ i, m (f i) * ∏ j ∈ Finset.univ.erase i, p (f j) =
        (∑ i, score (f i)) * ∏ i, p (f i) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hscore, mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => p (f j)) (Finset.mem_univ i)]
  have hsum : histFirstMoment n p m h =
      (∑ k, (h k : ℝ) * score k) * histMass n p h := by
    unfold histFirstMoment histMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases he : histogram f = h
    · rw [ite_eq_left he, ite_eq_left he, hproduct, hgroup, he]
    · simp [he]
  rw [hsum, mul_div_cancel_right₀ _ (ne_of_gt hobserved), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : 0 < p k <;> simp [score, hk]

end SilentCodonRates
