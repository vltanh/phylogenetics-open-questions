module

public import OrderedDisplays.Process
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Chain

variable {H X : Type} [Fintype H] (P : Chain H) (e : H → X → ℝ)

def transport (k : ℕ) : (H → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun := P.advance k
  map_add' u v := by
    funext h
    simp [advance,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    funext h
    simp [advance,Finset.mul_sum,mul_left_comm]

def readout : (H → ℝ) →ₗ[ℝ] ℝ where
  toFun := P.mean
  map_add' u v := by simp [mean,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by simp [mean,Finset.mul_sum,mul_left_comm]

def observe (x : X) : (H → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun f i := e i x * P.advance 1 f i
  map_add' u v := by
    change (fun i => e i x * P.transport 1 (u+v) i) = _
    rw [map_add]
    funext i
    simp [mul_add,transport]
  map_smul' a v := by
    change (fun i => e i x * P.transport 1 (a • v) i) = _
    rw [map_smul]
    funext i
    simp [mul_left_comm,transport]

def window (n : ℕ) : Submodule ℝ (H → ℝ) :=
  Submodule.span ℝ {f | ∃ w : List X, w.length ≤ n ∧ f = P.likelihood e w}

lemma window_one (n : ℕ) : (1 : H → ℝ) ∈ P.window e n :=
  Submodule.subset_span ⟨[],Nat.zero_le _,by rw [likelihood]⟩

lemma window_mono : Monotone (P.window e) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

lemma window_step {n : ℕ} (x : X) (v : H → ℝ) (h : v ∈ P.window e n) :
    P.observe e x v ∈ P.window e (n+1) := by
  refine Submodule.span_induction (p := fun v _ => P.observe e x v ∈ P.window e (n+1))
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨w,hw,rfl⟩
    exact Submodule.subset_span ⟨x::w,Nat.succ_le_succ hw,by rw [likelihood]; rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro a v _ hv
    rw [map_smul]
    exact Submodule.smul_mem _ _ hv

lemma window_null {n : ℕ} (h : ∀ w : List X, w.length ≤ n → P.law e w = 0)
    {v : H → ℝ} (hv : v ∈ P.window e n) : P.mean v = 0 := by
  change P.readout v = 0
  suffices hle : P.window e n ≤ LinearMap.ker P.readout from hle hv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw

lemma window_stop [Nonempty H] :
    ∃ n < Fintype.card H, P.window e n = P.window e (n+1) := by
  by_contra h
  have step : ∀ n, n < Fintype.card H → P.window e n < P.window e (n+1) :=
    fun n hn => lt_of_le_of_ne (P.window_mono e (Nat.le_succ _)) (fun he => h ⟨n,hn,he⟩)
  have rank : ∀ n, n ≤ Fintype.card H → n < Module.finrank ℝ (P.window e n) := by
    intro n hn
    induction n with
    | zero =>
      have h₁ : (⊥ : Submodule ℝ (H → ℝ)) < P.window e 0 :=
        bot_lt_iff_ne_bot.mpr ((P.window e 0).ne_bot_iff.mpr ⟨1,P.window_one e 0,one_ne_zero⟩)
      simpa using Submodule.finrank_lt_finrank_of_lt h₁
    | succ n ih =>
      exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt (step n hn))
  have hle := (P.window e (Fintype.card H)).finrank_le
  rw [Module.finrank_pi] at hle
  exact (rank _ le_rfl).not_ge hle

variable {P e} {n : ℕ}

lemma window_move [Fintype X] (he : ∀ i, ∑ x, e i x = 1)
    (stop : P.window e n = P.window e (n+1)) (v : H → ℝ) (hv : v ∈ P.window e n) :
    P.transport 1 v ∈ P.window e n := by
  have eq : P.transport 1 v = ∑ x, P.observe e x v := by
    funext i
    simp [Finset.sum_apply,observe,transport,← Finset.sum_mul,he]
  rw [eq,stop]
  exact Submodule.sum_mem _ (fun x _ => P.window_step e x v hv)

lemma window_score [Fintype X] (hp : P.invertible) (he : ∀ i, ∑ x, e i x = 1)
    (stop : P.window e n = P.window e (n+1)) (x : X) (v : H → ℝ) (hv : v ∈ P.window e n) :
    (fun i => e i x * v i) ∈ P.window e n := by
  let T := (P.transport 1).restrict (window_move he stop)
  have hi : Function.Injective T := by
    intro a b h
    exact Subtype.ext (hp (congrArg Subtype.val h))
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hi ⟨v,hv⟩
  have eq : P.advance 1 u.val = v := congrArg Subtype.val hu
  rw [stop,← eq]
  exact P.window_step e x u.val u.property

omit [Fintype H] in
/-- Coordinate multiplications separate any finite set of distinct emission vectors. -/
lemma isolate {W : Submodule ℝ (H → ℝ)} (score : ∀ x v, v ∈ W → (fun i => e i x * v i) ∈ W)
    (y : X → ℝ) (v : H → ℝ) (hv : v ∈ W) (S : Finset H) :
    ∃ u ∈ W, (∀ i, e i = y → u i = v i) ∧ (∀ i ∈ S, e i ≠ y → u i = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨v,hv,fun _ _ => rfl,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨u,hu,hv,hs⟩ := ih
    by_cases ha : e a = y
    · refine ⟨u,hu,hv,?_⟩
      intro i hi hn
      exact hs i ((Finset.mem_insert.mp hi).resolve_left (fun eq => hn (eq ▸ ha))) hn
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (Ne.symm ha)
    let d := y x - e a x
    have hd : d ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨_, W.smul_mem d⁻¹ (W.sub_mem (score x u hu) (W.smul_mem (e a x) hu)),?_,?_⟩
    · intro i hi
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hi,hv i hi,← sub_mul]
      exact inv_mul_cancel_left₀ hd _
    · intro i hi hn
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp
      · simp [hs i hi hn]

lemma window_test [Fintype X] (hp : P.invertible) (he : ∀ i, ∑ x, e i x = 1)
    (stop : P.window e n = P.window e (n+1)) (g : (X → ℝ) → ℝ)
    (v : H → ℝ) (hv : v ∈ P.window e n) : (fun i => g (e i) * v i) ∈ P.window e n := by
  classical
  let U := Finset.univ.image e
  let f (y : X → ℝ) (i : H) := if e i = y then v i else 0
  have h : ∀ y, f y ∈ P.window e n := by
    intro y
    obtain ⟨u,hu,ha,hb⟩ := isolate (window_score hp he stop) y v hv Finset.univ
    suffices f y = u from this ▸ hu
    funext i
    by_cases hi : e i = y
    · simp [f,hi,ha i hi]
    · simp [f,hi,hb i (Finset.mem_univ i) hi]
  have eq : (fun i => g (e i) * v i) = ∑ y ∈ U, g y • f y := by
    funext i
    have hi : e i ∈ U := Finset.mem_image_of_mem e (Finset.mem_univ i)
    simp [f,Finset.sum_apply,mul_ite,hi]
  rw [eq]
  exact Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ (h y))

theorem zero_signal [Nonempty H] [Fintype X] (hp : P.invertible) (he : ∀ i, ∑ x, e i x = 1)
    (hz : ∀ w : List X, w.length < Fintype.card H → P.law e w = 0)
    (w : List ((X → ℝ) → ℝ)) : P.test e w = 0 := by
  obtain ⟨n,hn,stop⟩ := P.window_stop e
  unfold test law
  apply P.window_null e (n := n) (fun w hw => hz w (lt_of_le_of_lt hw hn))
  induction w with
  | nil => rw [likelihood]; exact P.window_one e n
  | cons g w ih =>
    rw [likelihood]
    exact window_test hp he stop g _ (window_move he stop _ ih)

end Chain

end OrderedDisplays
