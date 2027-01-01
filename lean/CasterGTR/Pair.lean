module

public import CasterGTR.WeightedTrace
public import Mathlib.LinearAlgebra.Matrix.Trace
import Caster.Foundations.SiteLawAux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Normed

/-!
# A paired-column score on a finite alphabet

The quartet law is the product of two independent site laws on the same gene tree.
The derivative of the trace is a sum of Dirichlet forms. Strict decrease needs
just one positive off-diagonal rate, even if the chain is reducible.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Caster Wastral MeasureTheory

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {π : α → ℝ} {Q : Matrix α α ℝ}

/-- Strict trace monotonicity for a nonzero reversible rate matrix. Paper `lem:pair`. -/
theorem trace_strictAnti (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hr : IsReversible π Q) (hn : ∃ i j, i ≠ j ∧ 0 < Q i j) :
    StrictAnti (fun t => (transition Q t).trace) := by
  intro s t hst
  simpa only [wtrace, one_mul, Matrix.trace, Matrix.diag_apply] using
    wtrace_strictAnti hπ hQ hr hn (a := fun _ => 1) (fun _ => one_pos) hst

/-- The mean excess on a resolved quartet with total pendant length L and internal length x. -/
def traceGap (Q : Matrix α α ℝ) (L x : ℝ) : ℝ :=
  (transition Q L).trace - (transition Q (L + 2*x)).trace

theorem traceGap_zero (Q : Matrix α α ℝ) (L : ℝ) : traceGap Q L 0 = 0 := by
  simp [traceGap]

theorem traceGap_pos (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hr : IsReversible π Q) (hn : ∃ i j, i ≠ j ∧ 0 < Q i j) (L x : ℝ) (hx : 0 < x) :
    0 < traceGap Q L x :=
  sub_pos.mpr (trace_strictAnti hπ hQ hr hn (show L < L + 2*x by linarith))

/-- Conditional on the genealogy, the mean is bounded independently of the frequencies. -/
theorem trace_bound (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (transition Q t).trace ∧ (transition Q t).trace ≤ Fintype.card α := by
  simpa [wtrace, Matrix.trace] using
    wtrace_bound hQ ht (a := fun _ => 1) (fun _ => one_pos)

/-- The weighted inner product of two pair marginals is the trace at the sum distance. -/
theorem match_trace (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q) (s t : ℝ) :
    (∑ i, ∑ j, (π i * transition Q s i j) * (π i * transition Q t i j) / (π i * π j)) =
    (transition Q (s+t)).trace := by
  refine sum_congr rfl fun i _ => ?_
  change _ = transition Q (s+t) i i
  rw [siteLaw_transition_add]
  refine sum_congr rfl fun j _ => ?_
  rw [siteLaw_reversible hr t i j]
  have := hπ i
  have := hπ j
  field_simp

def hit (x i : α) : ℝ := if x = i then 1 else 0

/-- A double match between the ordered states in the first and second columns. -/
def ordered (π : α → ℝ) (a b c d : α × α) : ℝ :=
  if a.1 = c.2 ∧ b.1 = d.2 then 1 / (π a.1 * π b.1) else 0

/-- Reversing both ordered pairs or exchanging columns and sides simultaneously
preserves the double match. These four comparisons average the whole orbit. -/
def matchWeight (π : α → ℝ) (a b c d : α × α) : ℝ :=
  (ordered π a b c d + ordered π a b d c + ordered π c d a b + ordered π c d b a) / 4

omit [Fintype α] in
private theorem ordered_flip (π : α → ℝ) (a b c d : α × α) :
    ordered π b a d c = ordered π a b c d := by
  simp only [ordered, and_comm, mul_comm]

omit [Fintype α] in
/-- Paper `lem:pair`. -/
theorem matchWeight_symmetric (π : α → ℝ) : IsQuartetSymmetric (matchWeight π) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> unfold matchWeight
  · rw [ordered_flip π a b d c, ordered_flip π a b c d]
    ring
  · rw [ordered_flip π c d b a, ordered_flip π c d a b]
    ring
  · ring

omit [Fintype α] in
/-- Interchanging the two columns leaves the observed quartet score unchanged. Paper `lem:pair`. -/
theorem matchWeight_swap_columns (π : α → ℝ) (a b c d : α × α) :
    matchWeight π a.swap b.swap c.swap d.swap = matchWeight π a b c d := by
  have h (u v w z : α × α) :
      ordered π u.swap v.swap w.swap z.swap = ordered π w z u v := by
    simp only [ordered, Prod.fst_swap, Prod.snd_swap]
    by_cases e : u.2 = w.1 ∧ v.2 = z.1
    · simp [e.1, e.2]
    · rw [ite_eq_right e, ite_eq_right (fun t => e ⟨t.1.symm,t.2.symm⟩)]
  unfold matchWeight
  rw [h, h, h, h, ordered_flip π c d b a, ordered_flip π a b d c]
  ring

omit [Fintype α] in
theorem matchWeight_nonneg (hπ : ∀ i, 0 < π i) (a b c d : α × α) :
    0 ≤ matchWeight π a b c d := by
  have h (u v w z : α × α) : 0 ≤ ordered π u v w z := by
    unfold ordered
    split
    · exact div_nonneg one_pos.le (mul_pos (hπ _) (hπ _)).le
    · exact le_rfl
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _))
    (h _ _ _ _)) (by norm_num)

theorem ordered_sum (π : α → ℝ) (a b c d : α × α) :
    ordered π a b c d = ∑ i, ∑ j,
      (hit a.1 i * hit b.1 j) * (hit c.2 i * hit d.2 j) / (π i * π j) := by
  rw [sum_eq_single_of_mem a.1 (mem_univ _)]
  · rw [sum_eq_single_of_mem b.1 (mem_univ _)]
    · simp [hit, ordered, eq_comm, ← ite_and, and_comm, ite_div]
    · intro j _ h
      simp [hit, Ne.symm h]
  · intro i _ h
    simp [hit, Ne.symm h]

private def moment (L : α → α → α → α → ℝ) (f g h k : α → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, L a b c d * f a * g b * h c * k d

omit [DecidableEq α] in
private theorem commute6 {β : Type*} [Fintype β] (f : β → β → β → β → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, f a b c d i j) =
    ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d i j := by
  have comm (g : β → α → α → ℝ) : (∑ a, ∑ b, ∑ c, g a b c) = ∑ b, ∑ c, ∑ a, g a b c := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [comm (fun d i j => f _ _ _ d i j)]
  simp_rw [comm (fun c i j => ∑ d, f _ _ c d i j)]
  simp_rw [comm (fun b i j => ∑ c, ∑ d, f _ b c d i j)]
  exact comm _

private def push (Q : Matrix α α ℝ) (s : ℝ) (u : α) (f : α → ℝ) : ℝ :=
  ∑ a, transition Q s u a * f a

private theorem moment_expand (π : α → ℝ) (Q : Matrix α α ℝ) (a b c d x : ℝ)
    (f g h k : α → ℝ) :
    moment (quartetPatternProb π Q a b c d x) f g h k =
      ∑ u, ∑ v, π u * transition Q x u v *
        push Q a u f * push Q b u g * push Q c v h * push Q d v k := by
  unfold moment quartetPatternProb push
  simp only [sum_mul]
  rw [commute6]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [show π u * transition Q x u v * (∑ i, transition Q a u i * f i) *
      (∑ i, transition Q b u i * g i) * (∑ i, transition Q c v i * h i) *
      (∑ i, transition Q d v i * k i) = π u * transition Q x u v *
      (∑ i, transition Q d v i * k i) * (∑ i, transition Q c v i * h i) *
      (∑ i, transition Q b u i * g i) * (∑ i, transition Q a u i * f i) by ring]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

abbrev Pick (α : Type*) := α → α → α → α → α

def Marginal (π : α → ℝ) (Q : Matrix α α ℝ) (L : α → α → α → α → ℝ)
    (f g : Pick α) (s : ℝ) : Prop :=
  ∀ i j, (∑ a, ∑ b, ∑ c, ∑ d, L a b c d * hit (f a b c d) i * hit (g a b c d) j) =
    π i * transition Q s i j

private theorem Marginal.flip {L : α → α → α → α → ℝ} {f g : Pick α} {s : ℝ}
    (hp : Marginal π Q L f g s) (hr : IsReversible π Q) : Marginal π Q L g f s := by
  intro i j
  rw [siteLaw_reversible hr s i j, ← hp j i]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem sameSide (hr : IsReversible π Q) (a b : ℝ) (i j : α) :
    (∑ u, π u * transition Q a u i * transition Q b u j) = π i * transition Q (a+b) i j := by
  simp_rw [fun u => siteLaw_reversible hr a u i, siteLaw_transition_add, mul_sum, mul_assoc]

private theorem oppositeSides (hr : IsReversible π Q) (a c x : ℝ) (i j : α) :
    (∑ u, ∑ v, π u * transition Q x u v * transition Q a u i * transition Q c v j) =
    π i * transition Q (a + (x+c)) i j := by
  rw [← sameSide hr]
  refine sum_congr rfl fun u _ => ?_
  rw [siteLaw_transition_add, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem marginals (hQ : IsRateMatrix Q) (hr : IsReversible π Q) (a b c d x : ℝ) :
    let L := quartetPatternProb π Q a b c d x
    let A : Pick α := fun p _ _ _ => p
    let B : Pick α := fun _ p _ _ => p
    let C : Pick α := fun _ _ p _ => p
    let D : Pick α := fun _ _ _ p => p
    Marginal π Q L A B (a+b) ∧ Marginal π Q L C D (c+d) ∧
    Marginal π Q L A C (a+(x+c)) ∧ Marginal π Q L B D (b+(x+d)) ∧
    Marginal π Q L A D (a+(x+d)) ∧ Marginal π Q L B C (b+(x+c)) := by
  have ph (s : ℝ) (u i : α) : push Q s u (fun y => hit y i) = transition Q s u i := by
    simp [push, hit]
  have po (s : ℝ) (u : α) : push Q s u (fun _ => 1) = 1 := by
    simpa [push] using cons_transition_row hQ s u
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h := moment_expand π Q a b c d x (hit · i) (hit · j) (fun _ => 1) (fun _ => 1)
    simp only [moment, ph, po, mul_one] at h
    rw [h, ← sameSide hr]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← sum_mul, ← mul_sum, cons_transition_row hQ, mul_one]
  · intro i j
    have h := moment_expand π Q a b c d x (fun _ => 1) (fun _ => 1) (hit · i) (hit · j)
    simp only [moment, ph, po, mul_one] at h
    rw [h, sum_comm, ← sameSide hr]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul, ← sum_mul, siteLaw_stationary (stationary hQ hr)]
  · intro i j
    simpa only [moment, ph, po, mul_one, oppositeSides hr] using
      moment_expand π Q a b c d x (hit · i) (fun _ => 1) (hit · j) (fun _ => 1)
  · intro i j
    simpa only [moment, ph, po, mul_one, oppositeSides hr] using
      moment_expand π Q a b c d x (fun _ => 1) (hit · i) (fun _ => 1) (hit · j)
  · intro i j
    simpa only [moment, ph, po, mul_one, oppositeSides hr] using
      moment_expand π Q a b c d x (hit · i) (fun _ => 1) (fun _ => 1) (hit · j)
  · intro i j
    simpa only [moment, ph, po, mul_one, oppositeSides hr] using
      moment_expand π Q a b c d x (fun _ => 1) (hit · i) (hit · j) (fun _ => 1)

private def select (f : Pick α) (a b c d : α × α) : α × α :=
  (f a.1 b.1 c.1 d.1, f a.2 b.2 c.2 d.2)

private def pairMean (L R : α → α → α → α → ℝ) (w : α × α → α × α → α × α → α × α → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, L a.1 b.1 c.1 d.1 * R a.2 b.2 c.2 d.2 * w a b c d

private theorem ordered_mean (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q)
    {L R : α → α → α → α → ℝ} {f g h k : Pick α} {s t : ℝ}
    (hfg : Marginal π Q L f g s) (hhk : Marginal π Q R h k t) :
    pairMean L R (fun a b c d => ordered π (select f a b c d) (select g a b c d)
      (select h a b c d) (select k a b c d)) = (transition Q (s+t)).trace := by
  simp only [pairMean, ordered_sum, select, mul_sum]
  rw [commute6, ← match_trace hπ hr]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hfg, ← hhk]
  simp only [Fintype.sum_prod_type, sum_mul_sum, sum_div]
  iterate 8 refine sum_congr rfl fun _ _ => ?_
  ring

private theorem symmetrized_two (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q)
    {L R : α → α → α → α → ℝ} {f g h k : Pick α} {s t u v : ℝ}
    (hfg : Marginal π Q L f g s) (hhk : Marginal π Q L h k t)
    (hfg' : Marginal π Q R f g u) (hhk' : Marginal π Q R h k v) :
    pairMean L R (fun a b c d => matchWeight π (select f a b c d) (select g a b c d)
      (select h a b c d) (select k a b c d)) =
      ((transition Q (s+v)).trace + (transition Q (u+t)).trace)/2 := by
  have h₁ := ordered_mean hπ hr hfg hhk'
  have h₂ := ordered_mean hπ hr hfg (hhk'.flip hr)
  have h₃ := ordered_mean hπ hr hhk hfg'
  have h₄ := ordered_mean hπ hr hhk (hfg'.flip hr)
  rw [add_comm t u] at h₃ h₄
  unfold pairMean at *
  simp only [matchWeight, ← mul_div_assoc, mul_add, sum_add_distrib, ← sum_div]
  rw [h₁, h₂, h₃, h₄]
  ring

/-- With independent mutations on possibly different trees the mean averages
the traces for the two ways to assign a column to each side of the split. -/
theorem pair_mean_two (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q)
    {L₁ L₂ : α → α → α → α → ℝ} {s₁ s₂ t₁ t₂ : ℝ}
    (h₁ : Marginal π Q L₁ (fun a _ _ _ => a) (fun _ b _ _ => b) s₁)
    (h₂ : Marginal π Q L₁ (fun _ _ c _ => c) (fun _ _ _ d => d) t₁)
    (h₃ : Marginal π Q L₂ (fun a _ _ _ => a) (fun _ b _ _ => b) s₂)
    (h₄ : Marginal π Q L₂ (fun _ _ c _ => c) (fun _ _ _ d => d) t₂) :
    (∑ a : α × α, ∑ b : α × α, ∑ c : α × α, ∑ d : α × α,
      L₁ a.1 b.1 c.1 d.1 * L₂ a.2 b.2 c.2 d.2 * matchWeight π a b c d) =
    ((transition Q (s₁+t₂)).trace + (transition Q (s₂+t₁)).trace)/2 := by
  simpa only [pairMean, select] using symmetrized_two hπ hr h₁ h₂ h₃ h₄

private theorem symmetrized_mean (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q)
    {L : α → α → α → α → ℝ} {f g h k : Pick α} {s t : ℝ}
    (hfg : Marginal π Q L f g s) (hhk : Marginal π Q L h k t) :
    pairMean L L (fun a b c d => matchWeight π (select f a b c d) (select g a b c d)
      (select h a b c d) (select k a b c d)) = (transition Q (s+t)).trace := by
  rw [symmetrized_two hπ hr hfg hhk hfg hhk]
  ring

/-- The conditional expected scores for all resolutions, with no restrictions on the lengths.
The equalities for negative lengths are algebraic identities. Paper `lem:pair`. -/
theorem pair_means (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hr : IsReversible π Q)
    (a b c d x : ℝ) :
    let E := cons_quartetMean (quartetPairProb π Q) a b c d x
    let L := a + b + c + d
    E (matchWeight π) = (transition Q L).trace ∧
    E (toACBD (matchWeight π)) = (transition Q (L + 2*x)).trace ∧
    E (toADBC (matchWeight π)) = (transition Q (L + 2*x)).trace := by
  obtain ⟨hab, hcd, hac, hbd, had, hbc⟩ := marginals hQ hr a b c d x
  have ht := symmetrized_mean hπ hr hab hcd
  have hu := symmetrized_mean hπ hr hac hbd
  have hv := symmetrized_mean hπ hr had hbc
  rw [show a + b + (c+d) = a + b + c + d by ring] at ht
  rw [show a + (x+c) + (b + (x+d)) = a + b + c + d + 2*x by ring] at hu
  rw [show a + (x+d) + (b + (x+c)) = a + b + c + d + 2*x by ring] at hv
  exact ⟨ht, hu, hv⟩

/-- The paired score meets the gene-tree gap condition in the CASTER coalescent transfer. -/
theorem pair_hasGap (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hr : IsReversible π Q) :
    cons_HasGap (quartetPairProb π Q) (matchWeight π) (traceGap Q) := by
  intro a b c d x
  obtain ⟨ht, hu, hv⟩ := pair_means hπ hQ hr a b c d x
  rw [ht, hu, hv, traceGap, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- The weights are bounded for each fixed frequency vector. -/
theorem matchWeight_bounded (π : α → ℝ) :
    ∃ B : ℝ, ∀ a b c d, |matchWeight π a b c d| ≤ B := by
  let v (p : (α × α) × (α × α) × (α × α) × (α × α)) :=
    |matchWeight π p.1 p.2.1 p.2.2.1 p.2.2.2|
  exact ⟨∑ p, v p, fun a b c d => single_le_sum (f := v) (fun _ _ => abs_nonneg _)
    (mem_univ (a,b,c,d))⟩

/-- On an induced species quartet, the expected score of the species split is
strictly larger than the common score of its alternatives. -/
theorem pair_quartet_transfer (hπ : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hr : IsReversible π Q) (hn : ∃ i j, i ≠ j ∧ 0 < Q i j)
    {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f) {ρ : RateField}
    (hρ : IsQuartetRate ρ) :
    let law := fun H len x => treePairProb (X := Fin 4) H len π Q x
    let E := fun w => ∫ ω, cons_geneMean law S ρ w ω ∂sourcesLaw
    E (toACBD (matchWeight π)) < E (matchWeight π) ∧
    E (toACBD (matchWeight π)) = E (toADBC (matchWeight π)) := by
  obtain ⟨B, hb⟩ := matchWeight_bounded π
  exact (cons_prop1_four (cons_isPulley_pair hr) (matchWeight_symmetric π)
    (traceGap_zero Q) (traceGap_pos hπ hQ hr hn) (pair_hasGap hπ hQ hr) hb
    (fun _ _ hH hlen => cons_pairLaw_prob (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) hQ hr (fun i => (hπ i).le) hsum hH hlen)
    (cons_measurable_pairLaw π Q) hS hf hρ).2.2.2

omit [Fintype α] in
theorem matchWeight_measurable {Ω : Type*} [MeasurableSpace Ω] {p : Ω → α → ℝ}
    (hp : ∀ i, Measurable fun ω => p ω i) (a b c d : α × α) :
    Measurable fun ω => matchWeight (p ω) a b c d := by
  have h (u v w z : α × α) : Measurable fun ω => ordered (p ω) u v w z := by
    unfold ordered
    split
    · exact measurable_const.div ((hp _).mul (hp _))
    · exact measurable_const
  exact (((h _ _ _ _).add (h _ _ _ _)).add (h _ _ _ _) |>.add (h _ _ _ _)).div_const _

omit [Fintype α] in
theorem matchWeight_bounded_uniform {ε : ℝ} (hε : 0 < ε) (hp : ∀ i, ε ≤ π i)
    (a b c d : α × α) : |matchWeight π a b c d| ≤ 1 / ε^2 := by
  have h (u v w z : α × α) : ordered π u v w z ≤ 1 / ε^2 := by
    unfold ordered
    split
    · exact one_div_le_one_div_of_le (by positivity)
        (by rw [sq]; exact mul_le_mul (hp _) (hp _) hε.le (hε.le.trans (hp _)))
    · positivity
  rw [abs_of_nonneg (matchWeight_nonneg (fun i => hε.trans_le (hp i)) _ _ _ _)]
  unfold matchWeight
  linarith [h a b c d, h a b d c, h c d a b, h c d b a]

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem four_bound (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hr : IsReversible π Q)
    {H : Finset (Finset X)} (hH : IsBinaryHierarchy H) {len : Finset X → ℝ}
    (hlen : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) {a b c d : X}
    (hX : (univ : Finset X) = {a,b,c,d}) (hd : [a,b,c,d].Nodup) :
    (∑ z : X → α × α, treePairProb H len π Q z *
      matchWeight π (z a) (z b) (z c) (z d)) ≤ Fintype.card α := by
  have hu := cons_unrootedLen_nonneg hlen
  have key (u v w y : X) (hU : (univ : Finset X) = {u,v,w,y})
      (hD : [u,v,w,y].Nodup) (h : ({u,v} : Finset X) ∈ unroot H) :
      (∑ z : X → α × α, treePairProb H len π Q z *
        matchWeight π (z u) (z v) (z w) (z y)) ≤ Fintype.card α ∧
      (∑ z : X → α × α, treePairProb H len π Q z *
        matchWeight π (z u) (z w) (z v) (z y)) ≤ Fintype.card α := by
    let l := unrootedLen H len
    have E (f : α × α → α × α → α × α → α × α → ℝ) :
        (∑ z : X → α × α, treePairProb H len π Q z * f (z u) (z v) (z w) (z y)) =
        cons_quartetMean (quartetPairProb π Q) (l {u}) (l {v}) (l {w}) (l {y}) (l {u,v}) f := by
      simp_rw [cons_isPulley_pair hr H len hH u v w y hU hD h]
      exact cons_sum_four hU hD
        (fun p q r s => quartetPairProb π Q _ _ _ _ _ p q r s * f p q r s)
    obtain ⟨h₁, h₂, _⟩ := pair_means hπ hQ hr (l {u}) (l {v}) (l {w}) (l {y}) (l {u,v})
    have hL : 0 ≤ l {u} + l {v} + l {w} + l {y} :=
      add_nonneg (add_nonneg (add_nonneg (hu _) (hu _)) (hu _)) (hu _)
    exact ⟨((E (matchWeight π)).trans h₁).trans_le (trace_bound hQ hL).2,
      ((E (toACBD (matchWeight π))).trans h₂).trans_le
        (trace_bound hQ (add_nonneg hL (mul_nonneg (by norm_num) (hu _)))).2⟩
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := cons_nodup_four hd
  rcases cons_topology hX hd hH with h | h | h
  · exact (key a b c d hX hd h).1
  · exact (key a c b d (by rw [hX, insert_comm b c])
      (by simp [hab,hac,had,hbd,hcd,hbc.symm]) h).2
  · have e := (key a d b c (by rw [hX]; ext; simp only [mem_insert, mem_singleton]; tauto)
      (by simp [hab,hac,had,hbc,hbd.symm,hcd.symm]) h).2
    simp_rw [fun z : X → α × α => (matchWeight_symmetric π).2.1 (z a) (z b) (z d) (z c)] at e
    exact e

/-- On every resolved gene tree, the mean of any quartet score is at most the
alphabet size, even when the matched states are arbitrarily rare. -/
theorem tree_weight_bound (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hr : IsReversible π Q)
    {H : Finset (Finset X)} (hH : IsBinaryHierarchy H) {len : Finset X → ℝ}
    (hlen : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) (q : QuartetTree X) :
    (∑ z : X → α × α, treePairProb H len π Q z *
      quartetWeight (matchWeight π) q z) ≤ Fintype.card α := by
  obtain ⟨B,C,hq,hB,hC,hdisj,_⟩ := q.exists_eq_pair
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.1 hB
  obtain ⟨c,d,hcd,rfl⟩ := card_eq_two.1 hC
  have ha := disjoint_left.1 hdisj (mem_insert_self a {b})
  have hb := disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self b))
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  have hnd : [a,b,c,d].Nodup := by simp [hab,hcd,ha.1,ha.2,hb.1,hb.2]
  simp_rw [quartetWeight_eq (matchWeight_symmetric π) (s := q) (by simp [hq])
    (by simp [hq]) hnd]
  let T : Finset X := {a,b,c,d}
  have hT : T.Nonempty := ⟨a, by simp [T]⟩
  let a' : T := ⟨a, by simp [T]⟩
  let b' : T := ⟨b, by simp [T]⟩
  let c' : T := ⟨c, by simp [T]⟩
  let d' : T := ⟨d, by simp [T]⟩
  have hU : (univ : Finset T) = {a',b',c',d'} := by
    ext ⟨z,hz⟩
    simp only [mem_univ, true_iff, mem_insert, mem_singleton, a', b', c', d', Subtype.mk.injEq]
    simpa [T] using hz
  have hlen' : ∀ C ∈ restrictClusters T H, C ≠ univ → 0 ≤ restrictLen H len T C :=
    fun _ _ _ => sum_nonneg fun A hA => hlen A (mem_filter.1 hA).1 (mem_filter.1 hA).2.1
  exact (cons_sum_restrict_pair hH.1 hQ (stationary hQ hr) T hT (len := len)
    (fun y => matchWeight π (y a') (y b') (y c') (y d'))).trans_le
      (four_bound hπ hQ hr (cons_isBinaryHierarchy_restrict hH T hT) hlen' hU
        (List.Nodup.of_map Subtype.val hnd))

end CasterGTR
