module

public import RootBlob.ProcessDefs
public import RootBlob.QuartetAverage

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable {K : Kernel E} {S : ℝ} {f g h k : Weights E} {M : E → Weights E}

theorem av_const (hf : IsProbability f) (x : ℝ) : av f (fun _ => x) = x := by
  rw [av, ← Finset.sum_mul, hf.2, one_mul]

theorem av_mono (hf : IsProbability f) {u v : E → ℝ} (huv : ∀ i, u i ≤ v i) :
    av f u ≤ av f v :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (huv i) (hf.1 i)

theorem av_lower (hf : IsProbability f) {u : E → ℝ} {x : ℝ} (hu : ∀ i, x ≤ u i) :
    x ≤ av f u :=
  (av_const hf x).symm.le.trans (av_mono hf hu)

theorem av_upper (hf : IsProbability f) {u : E → ℝ} {x : ℝ} (hu : ∀ i, u i ≤ x) :
    av f u ≤ x :=
  (av_mono hf (v := fun _ => x) hu).trans (av_const hf x).le

theorem av_add (f u v : Weights E) : av f (fun i => u i + v i) = av f u + av f v := by
  simp [av, mul_add, Finset.sum_add_distrib]

theorem av_swap (f g : Weights E) (F : E → E → ℝ) :
    (av f fun a => av g fun b => F a b) = av g fun b => av f fun a => F a b := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem av_push (M : E → Weights E) (w F : Weights E) :
    av (push w M) F = av w fun i => av (M i) F := by
  simp only [av, push, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sum_push (hM : ∀ a, IsProbability (M a)) (w : Weights E) :
    ∑ i, push w M i = ∑ i, w i := by
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun a => (hM a).2, mul_one]

theorem prob_push (hM : ∀ a, IsProbability (M a)) (hf : IsProbability f) :
    IsProbability (push f M) :=
  ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hf.1 i) ((hM i).1 j),
   (sum_push hM f).trans hf.2⟩

theorem form_av (K : Kernel E) (f g h k : Weights E) :
    quartetForm K f g h k = av f fun a => av g fun b => av h fun c => av k fun d => K a b c d := by
  simp [quartetForm, av, Finset.mul_sum, mul_assoc]

theorem form_slices (K : Kernel E) (f g w : Weights E) :
    quartetForm K f g w w = av f fun a => av g fun b => slice K a b w := by
  simp [quartetForm, av, slice, Finset.mul_sum, mul_assoc]

theorem route_form (M : E → Weights E) (K : Kernel E) (f g h k : Weights E) :
    quartetForm (route M K) f g h k =
      quartetForm K (push f M) (push g M) (push h M) (push k M) := by
  simp only [form_av, route, av_push]
  congr 1
  funext a
  conv_rhs =>
    rw [av_swap (M a) g]
    arg 2; ext b
    arg 2; ext i
    rw [av_swap (M b) h]
    arg 2; ext c
    arg 2; ext j
    rw [av_swap (M c) k]
  conv_rhs =>
    arg 2; ext b
    rw [av_swap (M a) h]
    arg 2; ext c
    arg 2; ext i
    rw [av_swap (M b) k]
  conv_rhs =>
    arg 2; ext b
    arg 2; ext c
    rw [av_swap (M a) k]

theorem swap_first (hK : QuartetLaws K) (f g h k : Weights E) :
    quartetForm K f g h k = quartetForm K g f h k := by
  simp only [form_av]
  rw [av_swap f g]
  refine congrArg (av g) (funext fun b => congrArg (av f) (funext fun a =>
    congrArg (av h) (funext fun c => congrArg (av k) (funext fun d => ?_))))
  exact hK.pair_left a b c d

theorem swap_pairs (hK : QuartetLaws K) (f g h k : Weights E) :
    quartetForm K f g h k = quartetForm K h k f g := by
  simp only [form_av]
  conv_lhs =>
    arg 2; ext a
    rw [av_swap g h]
    arg 2; ext c
    rw [av_swap g k]
  rw [av_swap f h]
  conv_lhs =>
    arg 2; ext c
    rw [av_swap f k]
  refine congrArg (av h) (funext fun c => congrArg (av k) (funext fun d =>
    congrArg (av f) (funext fun a => congrArg (av g) (funext fun b => ?_))))
  exact hK.pair_swap a b c d

theorem form_resolution (hK : QuartetLaws K) (hf : IsProbability f)
    (hg : IsProbability g) (hh : IsProbability h) (hk : IsProbability k) :
    quartetForm K f g h k + quartetForm K f h g k + quartetForm K f k g h = 1 := by
  simp only [form_av]
  conv_lhs =>
    lhs; rhs; arg 2; ext a
    rw [av_swap h g]
  conv_lhs =>
    rhs; arg 2; ext a
    rw [av_swap k g]
    arg 2; ext b
    rw [av_swap k h]
  simp only [← av_add, hK.resolution, av_const hk, av_const hh, av_const hg, av_const hf]

theorem route_laws (hM : ∀ a, IsProbability (M a)) (hK : QuartetLaws K) :
    QuartetLaws (route M K) :=
  ⟨fun _ _ _ _ => swap_first hK _ _ _ _, fun _ _ _ _ => quartetForm_swap_last K hK _ _ _ _,
   fun _ _ _ _ => swap_pairs hK _ _ _ _,
   fun a b c d => form_resolution hK (hM a) (hM b) (hM c) (hM d)⟩

variable [DecidableEq E]

theorem prob_point (a : E) : IsProbability (point a) :=
  ⟨by intro i; unfold point; split <;> norm_num, by simp [point]⟩

theorem slice_point (K : Kernel E) (a b : E) (w : Weights E) :
    quartetForm K (point a) (point b) w w = slice K a b w := by
  simp [form_slices, av, point]

theorem form_point (K : Kernel E) (a b c d : E) :
    quartetForm K (point a) (point b) (point c) (point d) = K a b c d := by
  simp [form_av, av, point]

theorem push_point (M : E → Weights E) (a : E) : push (point a) M = M a := by
  funext i
  simp [push, point]

omit [DecidableEq E] in
/-- `lem:move` A stochastic transition preserves the entry and slice bounds. -/
theorem Good.route (hK : Good S K) (hM : ∀ a, IsProbability (M a)) :
    Good S (Process.route M K) := by
  classical
  refine ⟨route_laws hM hK.laws, hK.pos, hK.le_one, ?_, ?_⟩
  · intro a b c d
    rw [Process.route, form_av]
    exact av_lower (hM a) fun i => av_lower (hM b) fun j =>
      av_lower (hM c) fun k => av_lower (hM d) fun l => hK.entry i j k l
  · intro a b w
    rw [← slice_point, route_form, push_point, push_point, form_slices, ← sum_push hM w]
    exact av_lower (hM a) fun i => av_lower (hM b) fun j => hK.energy i j _

end RootBlob.Process
