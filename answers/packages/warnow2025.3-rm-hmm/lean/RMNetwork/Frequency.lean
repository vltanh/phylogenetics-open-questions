module
public import RMNetwork.Switch
import Mathlib.Tactic
noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

private structure WordChain (n r q : ℕ) where
  N : Network n r
  μ : ℝ
  p : ℝ
  admissible : Admissible q μ p
  tot : ∀ s, ∑ x : Pattern n q, emission N μ s x = 1
  pos : ∀ s (x : Pattern n q), 0 ≤ emission N μ s x

namespace WordChain

variable {n r q : ℕ} (C : WordChain n r q)

private def condAvg (m : ℕ) (a : Choice r) (g : List (Pattern n q) → ℝ) :=
  ∑ v : Word n q m, suffixLaw C.N C.μ C.p (List.ofFn v) a * g (List.ofFn v)

private def avg (m : ℕ) (g : List (Pattern n q) → ℝ) :=
  ∑ v : Word n q m, wordLaw C.N C.μ C.p (List.ofFn v) * g (List.ofFn v)

private def minorant : ℝ := (min C.p (1-C.p))^r

private def scale : ℝ := 1 / (C.minorant * 2^r)

private lemma minorant_pos : 0 < C.minorant :=
  pow_pos (lt_min C.admissible.2.2.1 (sub_pos.mpr C.admissible.2.2.2.1)) _

private lemma scale_pos : 0 < C.scale :=
  one_div_pos.mpr (mul_pos C.minorant_pos (by positivity))

private lemma minorant_le (a b : Choice r) : C.minorant ≤ transition C.p a b := by
  have h := lt_min C.admissible.2.2.1 (sub_pos.mpr C.admissible.2.2.2.1)
  unfold minorant transition
  rw [show min C.p (1-C.p) ^ r = ∏ _i : Fin r, min C.p (1-C.p) by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => h.le) (fun _ _ => by
    split
    · exact min_le_right _ _
    · exact min_le_left _ _)

private lemma tr_pos (a b : Choice r) : 0 < transition C.p a b :=
  C.minorant_pos.trans_le (C.minorant_le a b)

private lemma suffix_nn (v : List (Pattern n q)) (a : Choice r) :
    0 ≤ suffixLaw C.N C.μ C.p v a := by
  induction v generalizing a with
  | nil => simp [suffixLaw]
  | cons x v ih =>
    rw [suffixLaw]
    exact sum_nonneg fun b _ => mul_nonneg
      (mul_nonneg (C.tr_pos a b).le (C.pos b x)) (ih b)

private lemma word_nn (v : List (Pattern n q)) :
    0 ≤ wordLaw C.N C.μ C.p v := by
  rw [word_mean]
  exact div_nonneg (sum_nonneg (fun a _ => C.suffix_nn v a)) (by positivity)

private lemma avg_eq (m : ℕ) (g : List (Pattern n q) → ℝ) :
    C.avg m g = (∑ a, C.condAvg m a g) / 2^r := by
  unfold avg condAvg
  rw [sum_comm (s := univ) (t := univ) (f := fun a (v : Word n q m) =>
    suffixLaw C.N C.μ C.p (List.ofFn v) a * g (List.ofFn v)), sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [word_mean, ← sum_mul, div_mul_eq_mul_div]

private lemma cond_step (m : ℕ) (a : Choice r) (g : List (Pattern n q) → ℝ) :
    C.condAvg (m+1) a g =
      ∑ b, ∑ x, transition C.p a b * emission C.N C.μ b x *
        C.condAvg m b (fun v => g (x :: v)) := by
  unfold condAvg
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Pattern n q)).sum_comp,
    Fintype.sum_prod_type, sum_comm (f := fun b x =>
      transition C.p a b * emission C.N C.μ b x *
        ∑ v : Word n q m, suffixLaw C.N C.μ C.p (List.ofFn v) b * g (x :: List.ofFn v))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv_apply, List.ofFn_cons, suffixLaw, sum_mul]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

private lemma cond_tail (m : ℕ) (a : Choice r) (g : List (Pattern n q) → ℝ) :
    C.condAvg (m+1) a (fun v => g v.tail) =
      ∑ b, transition C.p a b * C.condAvg m b g := by
  rw [C.cond_step]
  refine sum_congr rfl fun b _ => ?_
  simp only [List.tail_cons, ← sum_mul, ← mul_sum, C.tot, mul_one]

private lemma avg_tail (m : ℕ) (g : List (Pattern n q) → ℝ) :
    C.avg (m+1) (fun v => g v.tail) = C.avg m g := by
  rw [C.avg_eq, C.avg_eq]
  simp_rw [C.cond_tail]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  simp_rw [transition_symm C.p _ b, ← sum_mul, transition_total, one_mul]

private lemma cond_const (m : ℕ) (a : Choice r) (v : ℝ) :
    C.condAvg m a (fun _ => v) = v := by
  induction m generalizing a with
  | zero => simp [condAvg, suffixLaw, Word]
  | succ m ih =>
    rw [C.cond_tail m a (fun _ => v)]
    simp_rw [ih, ← sum_mul, transition_total, one_mul]

private lemma avg_const (m : ℕ) (v : ℝ) :
    C.avg m (fun _ => v) = v := by
  rw [C.avg_eq]
  simp [C.cond_const, Choice]

private lemma cond_abs {m : ℕ} (a : Choice r) {g : List (Pattern n q) → ℝ} {K : ℝ}
    (h : ∀ v, |g v| ≤ K) : |C.condAvg m a g| ≤ K := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (C.cond_const m a K).le
  refine sum_le_sum fun w _ => ?_
  rw [abs_mul, abs_of_nonneg (C.suffix_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h _) (C.suffix_nn _ _)

private lemma step_abs {m : ℕ} (a : Choice r) {g : List (Pattern n q) → ℝ} {K : ℝ}
    (h : ∀ b x, |C.condAvg m b (fun v => g (x :: v))| ≤ K) :
    |C.condAvg (m+1) a g| ≤ K := by
  apply le_trans _ (C.cond_const (m+1) a K).le
  rw [C.cond_step, C.cond_step]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have pos := mul_nonneg (C.tr_pos a b).le (C.pos b x)
  rw [abs_mul, abs_of_nonneg pos, C.cond_const]
  exact mul_le_mul_of_nonneg_left (h b x) pos

private lemma avg_le {m : ℕ} {g : List (Pattern n q) → ℝ} {K : ℝ}
    (h : ∀ a, C.condAvg m a g ≤ K) : C.avg m g ≤ K := by
  apply le_trans _ (C.avg_const m K).le
  rw [C.avg_eq, C.avg_eq]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun a _ => (h a).trans_eq (C.cond_const m a K).symm) (by positivity)

private lemma contract (a : Choice r) (z : Choice r → ℝ) (hz : ∑ b, z b = 0)
    (bound : ∀ b, |z b| ≤ C.scale) :
    |∑ b, transition C.p a b * z b| ≤ C.scale - 1 := by
  have eq : ∑ b, (transition C.p a b - C.minorant) * z b =
      ∑ b, transition C.p a b * z b := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  rw [← eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ b, (transition C.p a b - C.minorant) * C.scale := by
      refine sum_le_sum fun b _ => ?_
      have nn := sub_nonneg.mpr (C.minorant_le a b)
      rw [abs_mul, abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (bound b) nn
    _ = C.scale - 1 := by
      rw [← sum_mul, sum_sub_distrib, transition_total, sum_const, card_univ,
        nsmul_eq_mul, sub_mul, one_mul, mul_comm _ C.minorant]
      have h := C.minorant_pos
      simp [Choice, scale]
      field_simp

private lemma prefix_mass (w : List (Pattern n q)) (m : ℕ) (a : Choice r)
    (h : w.length ≤ m) :
    C.condAvg m a (fun v => if v.take w.length = w then 1 else 0) =
      suffixLaw C.N C.μ C.p w a := by
  induction w generalizing a m with
  | nil => simpa [suffixLaw] using C.cond_const m a 1
  | cons x w ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      rw [C.cond_step, suffixLaw]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_eq_single x]
      · simpa only [List.length_cons, List.take_succ_cons, List.cons.injEq,
          true_and] using congrArg (transition C.p a b * emission C.N C.μ b x * ·)
          (ih m b (by simpa using h))
      · intro y _ hy
        simp [hy, C.cond_const]
      · simp

private lemma suffix_le (w : List (Pattern n q)) (a : Choice r) :
    suffixLaw C.N C.μ C.p w a ≤ 1 := by
  rw [← C.prefix_mass w w.length a le_rfl]
  apply (le_abs_self _).trans
  apply C.cond_abs
  intro v
  split <;> norm_num

private lemma word_le (w : List (Pattern n q)) : wordLaw C.N C.μ C.p w ≤ 1 := by
  have h := C.avg_le (m := w.length) (g := fun v => if v.take w.length = w then 1 else 0)
    (fun a => (C.prefix_mass w w.length a le_rfl).trans_le (C.suffix_le w a))
  rw [C.avg_eq] at h
  simp_rw [C.prefix_mass w w.length _ le_rfl] at h
  rwa [word_mean]

private def centered (w data : List (Pattern n q)) : ℝ :=
  (if data.take w.length = w then 1 else 0) - wordLaw C.N C.μ C.p w

private def errors (w : List (Pattern n q)) (s : ℕ) (data : List (Pattern n q)) : ℝ :=
  ∑ i ∈ range s, C.centered w (data.drop i)

private lemma deviation (w data : List (Pattern n q)) : |C.centered w data| ≤ 1 := by
  have lo := C.word_nn w
  have hi := C.word_le w
  unfold centered
  split <;> rw [abs_le] <;> constructor <;> linarith

private lemma centered_zero (w : List (Pattern n q)) (m : ℕ) (h : w.length ≤ m) :
    C.avg m (C.centered w) = 0 := by
  have h' : C.avg m (fun data => if data.take w.length = w then 1 else 0) =
      wordLaw C.N C.μ C.p w := by
    rw [C.avg_eq, word_mean]
    simp_rw [C.prefix_mass w m _ h]
  have sub (g f : List (Pattern n q) → ℝ) :
      C.avg m (fun v => g v - f v) = C.avg m g - C.avg m f := by
    simp only [avg, mul_sub, sum_sub_distrib]
  unfold centered
  rw [sub, h', C.avg_const, sub_self]

private lemma errors_zero (w data : List (Pattern n q)) : C.errors w 0 data = 0 := by
  simp [errors]

private lemma errors_succ (w data : List (Pattern n q)) (s : ℕ) :
    C.errors w (s+1) data = C.centered w data + C.errors w s data.tail := by
  simp [errors, sum_range_succ', add_comm, List.drop_tail]

private lemma cond_add (m : ℕ) (a : Choice r) (g f : List (Pattern n q) → ℝ) :
    C.condAvg m a (fun v => g v + f v) = C.condAvg m a g + C.condAvg m a f := by
  simp only [condAvg, mul_add, sum_add_distrib]

private lemma avg_add (m : ℕ) (g f : List (Pattern n q) → ℝ) :
    C.avg m (fun v => g v + f v) = C.avg m g + C.avg m f := by
  simp only [avg, mul_add, sum_add_distrib]

private lemma errors_mean (w : List (Pattern n q)) (hw : 0 < w.length)
    (s m : ℕ) (hm : s + w.length ≤ m+1) :
    C.avg m (C.errors w s) = 0 ∧ ∀ a, |C.condAvg m a (C.errors w s)| ≤ C.scale := by
  induction s generalizing m with
  | zero =>
    have e : C.errors w 0 = (fun _ => 0) := funext (C.errors_zero w)
    simp [e, C.cond_const, C.avg_const, C.scale_pos.le]
  | succ s ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hmean, hb⟩ := ih m (by omega)
      have step : C.errors w (s+1) =
          fun data => C.centered w data + C.errors w s data.tail :=
        funext fun data => C.errors_succ w data s
      rw [step]
      constructor
      · rw [C.avg_add (m+1) (C.centered w) (fun v => C.errors w s v.tail),
          C.avg_tail, hmean, C.centered_zero w (m+1) (by omega), zero_add]
      intro a
      have zero : ∑ b, C.condAvg m b (C.errors w s) = 0 := by
        rw [C.avg_eq] at hmean
        exact (div_eq_zero_iff.mp hmean).resolve_right (by positivity)
      rw [C.cond_add (m+1) a (C.centered w) (fun v => C.errors w s v.tail), C.cond_tail]
      refine (abs_add_le _ _).trans ?_
      have left := C.cond_abs (m := m+1) a (C.deviation w)
      have right := C.contract a (fun b => C.condAvg m b (C.errors w s)) zero hb
      linarith

private lemma prefix_product (w : List (Pattern n q)) (hw : 0 < w.length)
    (d s m : ℕ) (hm : s + w.length ≤ m+1) (a : Choice r)
    (g : List (Pattern n q) → ℝ) (hg : ∀ v, |g v| ≤ 1) :
    |C.condAvg m a (fun v => g (v.take d) * C.errors w s v)| ≤ d + C.scale := by
  induction d generalizing s m a g with
  | zero =>
    have hb := (C.errors_mean w hw s m hm).2 a
    have h :
        C.condAvg m a (fun v => g (v.take 0) * C.errors w s v) =
        g [] * C.condAvg m a (C.errors w s) := by
      simp only [condAvg, List.take_zero, mul_sum]
      exact sum_congr rfl fun v _ => mul_left_comm _ _ _
    rw [h, abs_mul, Nat.cast_zero, zero_add]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg [])).trans hb
  | succ d ih =>
    cases s with
    | zero =>
      have sc := C.scale_pos
      simp only [C.errors_zero, mul_zero, C.cond_const, abs_zero]
      positivity
    | succ s =>
      cases m with
      | zero => omega
      | succ m =>
        let f := fun v => g (List.take (d+1) v) * C.centered w v
        let f' := fun v => g (List.take (d+1) v) * C.errors w s v.tail
        have h : (fun v => g (List.take (d+1) v) * C.errors w (s+1) v) =
            fun v => f v + f' v := by
          funext v
          rw [C.errors_succ, mul_add]
        have hf : |C.condAvg (m+1) a f| ≤ 1 := by
          apply C.cond_abs
          intro v
          unfold f
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (C.deviation w v)
        have hf' : |C.condAvg (m+1) a f'| ≤ d + C.scale := by
          apply C.step_abs
          intro b x
          simpa only [f', List.take_succ_cons, List.tail_cons] using
            ih s m (by omega) b (fun u => g (x :: u)) (fun _ => hg _)
        rw [h, C.cond_add, Nat.cast_succ]
        apply (abs_add_le _ _).trans
        linarith only [hf,hf']

private lemma cross_bound (w : List (Pattern n q)) (hw : 0 < w.length)
    (s m : ℕ) (hm : s + w.length ≤ m+1) :
    C.avg m (fun v => C.centered w v * C.errors w s v) ≤ w.length + C.scale := by
  apply C.avg_le
  intro a
  apply (le_abs_self _).trans
  simpa only [centered, List.take_take, min_self] using
    C.prefix_product w hw w.length s m hm a (C.centered w) (C.deviation w)

private lemma square_step (w : List (Pattern n q)) (s m : ℕ) :
    C.avg (m+1) (fun v => (C.errors w (s+1) v)^2) ≤
      C.avg m (fun v => (C.errors w s v)^2) +
        2 * C.avg (m+1) (fun v => C.centered w v * C.errors w (s+1) v) := by
  rw [← C.avg_tail m (fun v => (C.errors w s v)^2)]
  unfold avg
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm 2, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (C.word_nn _)
  simp only [C.errors_succ]
  nlinarith only [sq_nonneg (C.centered w (List.ofFn v))]

private lemma squares (w : List (Pattern n q)) (hw : 0 < w.length)
    (s m : ℕ) (hm : s + w.length ≤ m+1) :
    C.avg m (fun v => (C.errors w s v)^2) ≤ (s : ℝ) * (2 * (w.length + C.scale)) := by
  induction s generalizing m with
  | zero => simp [C.errors_zero, C.avg_const]
  | succ s ih =>
    cases m with
    | zero => omega
    | succ m =>
      refine (C.square_step w s m).trans ?_
      have first := ih m (by omega)
      have second := C.cross_bound w hw (s+1) (m+1) hm
      rw [Nat.cast_succ]
      linarith only [first, second]

private lemma errors_eq (w data : List (Pattern n q)) (s : ℕ) (hs : 0 < s) :
    C.errors w s data / s =
      empirical s w.length data w - wordLaw C.N C.μ C.p w := by
  have hp : (s : ℝ) ≠ 0 := by positivity
  unfold errors centered empirical
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hp]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  simp only [decide_eq_true_eq, sum_boole]

private lemma variance {k : ℕ} (w : Word n q k) (hk : 0 < k)
    (s : ℕ) (hs : 0 < s) :
    C.avg (s+k-1) (fun v =>
      (empirical s k v (List.ofFn w) - wordLaw C.N C.μ C.p (List.ofFn w))^2)
      ≤ 2 * ((k : ℝ) + C.scale) / s := by
  have he (v : List (Pattern n q)) :
      empirical s k v (List.ofFn w) - wordLaw C.N C.μ C.p (List.ofFn w) =
        C.errors (List.ofFn w) s v / s := by
    simpa only [List.length_ofFn] using (C.errors_eq (List.ofFn w) v s hs).symm
  have hg := C.squares (List.ofFn w) (by simpa) s (s+k-1)
    (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hg
  simp_rw [he, div_pow]
  unfold avg
  simp_rw [← mul_div_assoc, ← sum_div]
  refine (div_le_div_of_nonneg_right hg (by positivity)).trans_eq ?_
  field_simp

private lemma total_mass (m : ℕ) :
    ∑ v : Word n q m, wordLaw C.N C.μ C.p (List.ofFn v) = 1 := by
  simpa only [avg, mul_one] using C.avg_const m 1

end WordChain

private lemma markov_factor (s u : ℝ) (hs : 0 < s) (bad : ¬ |u|^4 ≤ 1/(16*s)) :
    1 ≤ 4 * Real.sqrt s * u^2 := by
  have hi := not_le.mp bad
  rw [← abs_pow, abs_of_nonneg (by positivity)] at hi
  have h := (div_lt_iff₀ (by positivity : 0 < 16*s)).mp hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
  linarith only [h]

private lemma transfer {D W : Type} [Fintype D] [Fintype W]
    (p : D → ℝ) (loss : W → D → ℝ) (s B : ℝ) (hs : 0 < s)
    (win : D → Prop) [DecidablePred win]
    (nonneg : ∀ v, 0 ≤ p v) (total : ∑ v, p v = 1)
    (bound : ∀ w, ∑ v, p v * (loss w v)^2 ≤ B / s)
    (good : ∀ v, (∀ w, |loss w v|^4 ≤ 1/(16*s)) → win v) :
    1 - Fintype.card W * (4*B) / Real.sqrt s ≤ (∑ v, if win v then p v else 0) ∧
    (∑ v, if win v then p v else 0) ≤ 1 := by
  constructor
  · rw [sub_le_comm, ← total, ← sum_sub_distrib]
    let cost (w : W) (v : D) := 4 * Real.sqrt s * (p v * (loss w v)^2)
    have pos (w v) : 0 ≤ cost w v := by
      unfold cost
      have := nonneg v
      positivity
    calc
      _ ≤ ∑ v, ∑ w, cost w v := by
        refine sum_le_sum fun v _ => ?_
        by_cases hv : win v
        · rw [ite_eq_left hv, sub_self]
          exact sum_nonneg fun w _ => pos w v
        rw [ite_eq_right hv, sub_zero]
        obtain ⟨w,hw⟩ := not_forall.mp (mt (good v) hv)
        refine le_trans ?_ (single_le_sum (f := fun i => cost i v)
          (fun i _ => pos i v) (mem_univ w))
        exact (le_mul_of_one_le_right (nonneg v) (markov_factor s _ hs hw)).trans_eq (by
          unfold cost
          ring)
      _ ≤ ∑ _ : W, 4 * Real.sqrt s * (B / s) := by
        rw [sum_comm]
        refine sum_le_sum fun w _ => ?_
        unfold cost
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (bound w) (by positivity)
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul,
          show 4 * Real.sqrt s * (B / s) = 4 * B * (Real.sqrt s / s) by ring,
          Real.sqrt_div_self]
        ring
  · apply le_trans _ total.le
    refine sum_le_sum fun v _ => ?_
    split
    · exact le_rfl
    · exact nonneg v

public section

theorem empirical_control {n r q k : ℕ} (N : Network n r)
    (μ p : ℝ) (params : Admissible q μ p)
    (tot : ∀ s, ∑ x : Pattern n q, emission N μ s x = 1)
    (pos : ∀ s (x : Pattern n q), 0 ≤ emission N μ s x)
    (hk : 0 < k)
    (wins : ℕ → List (Pattern n q) → Prop)
    (good : ∀ᶠ s : ℕ in atTop, ∀ data : List (Pattern n q),
      (∀ w : Word n q k,
       |empirical s k data (List.ofFn w) - wordLaw N μ p (List.ofFn w)|^4 ≤
          1/(16*(s:ℝ))) → wins s data) :
    Tendsto (fun s : ℕ => ∑ w : Word n q (s + k - 1),
      if wins s (List.ofFn w) then wordLaw N μ p (List.ofFn w) else 0) atTop (nhds 1) := by
  let C : WordChain n r q := ⟨N, μ, p, params, tot, pos⟩
  let B := 2 * ((k : ℝ) + C.scale)
  let A := (Fintype.card (Word n q k) : ℝ) * (4 * B)
  let mass (s : ℕ) := ∑ v : Word n q (s+k-1),
    if wins s (List.ofFn v) then wordLaw N μ p (List.ofFn v) else 0
  have bounds : ∀ᶠ s : ℕ in atTop,
      1 - A / Real.sqrt s ≤ mass s ∧ mass s ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0, good] with s hs h
    exact transfer
      (fun v : Word n q (s+k-1) => wordLaw N μ p (List.ofFn v))
      (fun (w : Word n q k) v =>
        empirical s k (List.ofFn v) (List.ofFn w) - wordLaw N μ p (List.ofFn w))
      s B (by positivity) (fun v => wins s (List.ofFn v))
      (fun v => C.word_nn _) (C.total_mass _) (fun w => C.variance w hk s hs)
      (fun v => h (List.ofFn v))
  have decay : Tendsto (fun s : ℕ => A / Real.sqrt s) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lower := (tendsto_const_nhds (x := (1:ℝ))).sub decay
  rw [sub_zero] at lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end

end RMNetwork
