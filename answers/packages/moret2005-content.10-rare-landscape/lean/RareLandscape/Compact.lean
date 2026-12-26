module

public import RareLandscape.Trial

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {X V I : Type*} [DecidableEq V] (T : Tree X V) {l : Filter I} {ε β : I → ℝ}

def ratio (a : ℝ) (t : Times V) : Times V := fun e => t e / a
omit [DecidableEq V] in
lemma ratio_mul (a : ℝ) (ha : 0 < a) (t : Times V) : scaled a (ratio a t) = t :=
  funext fun _ => mul_div_cancel₀ _ ha.ne'

lemma ratio_length (a : ℝ) (t : Times V) : Length T (ratio a t) = Length T t / a := by
  simp only [Length,ratio,sum_div]

lemma arc_le_length (t : Times V) (h : NonnegTimes T t) (e : V × V) (he : e ∈ T.arcs) :
    t e ≤ Length T t := single_le_sum h he

lemma ratio_bound (a : ℝ) (ha : 0 < a) (t : Times V) (ht : NonnegTimes T t)
    (C : ℝ) (hC : Length T t ≤ C*a) :
    ∀ e ∈ T.arcs, 0 ≤ ratio a t e ∧ ratio a t e ≤ C :=
  fun e he => ⟨div_nonneg (ht e he) ha.le, (div_le_iff₀ ha).mpr
    ((arc_le_length T t ht e he).trans hC)⟩

lemma compact_subseq [Fintype V] (z : ℕ → Times V) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ∀ e ∈ T.arcs, 0 ≤ z n e ∧ z n e ≤ C) :
    ∃ w : Times V, NonnegTimes T w ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ e ∈ T.arcs, Tendsto (fun i => z (φ i) e) atTop (𝓝 (w e)) := by
  let x (n : ℕ) (e : V × V) := if e ∈ T.arcs then z n e else 0
  have hx (n : ℕ) : x n ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => C) := by
    constructor
    · intro e
      by_cases h : e ∈ T.arcs
      · simpa [x,h] using (hb n e h).1
      simp [x,h]
    · intro e
      by_cases h : e ∈ T.arcs
      · simpa [x,h] using (hb n e h).2
      simpa [x,h] using hC
  obtain ⟨w,hw,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨w,fun e _ => hw.1 e,φ,hφ,fun e he => ?_⟩
  simpa [Function.comp_def,x,he] using (tendsto_pi_nhds.mp hl e)

lemma Ray.comp {J : Type*} {k : Filter J} {f : J → I} (he : Ray l ε) (hf : Tendsto f k l) :
    Ray k (ε ∘ f) :=
  ⟨he.lim.comp hf,hf.eventually he.pos⟩

lemma Ray.right (he : Ray l ε) : Tendsto ε l RightZero :=
  tendsto_nhdsWithin_iff.mpr ⟨he.lim,he.pos⟩

lemma small_seq {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n)
    (he : ∀ n, ε n ≤ 1/((n:ℝ)+1)) : Ray atTop ε :=
  ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => (hp n).le)
    (Eventually.of_forall he),Eventually.of_forall hp⟩

lemma ray_criterion (p : ℝ → Prop) (hp : ∀ᶠ x in RightZero, p x) (g : ℝ → ℝ) (a : ℝ)
    (h : ∀ x : ℕ → ℝ, Ray atTop x → (∀ n, p (x n)) →
      ∃ φ : ℕ → ℕ, Tendsto (fun i => g (x (φ i))) atTop (𝓝 a)) :
    Tendsto g RightZero (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  by_contra hn
  have hu (n : ℕ) : ∃ x, 0 < x ∧ x ≤ 1/((n:ℝ)+1) ∧ p x ∧ ¬dist (g x) a < δ := by
    by_contra! hm
    apply hn
    filter_upwards [right_pos,hp,right_tends.eventually_lt_const
      (by positivity : (0:ℝ) < 1/((n:ℝ)+1))] with x hx hx' h₀ using hm x hx h₀.le hx'
  choose x hx h₀ hx' hn' using hu
  obtain ⟨φ,hφ⟩ := h x (small_seq hx h₀) hx'
  obtain ⟨n,h⟩ := (Metric.tendsto_nhds.mp hφ δ hδ).exists
  exact hn' _ h

end RareLandscapeProof
