module
public import DoubleHits.Average
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {I S K : Type} [Fintype I] [Fintype S] [Fintype K]

omit [Fintype I] [Fintype K] in
theorem project (w : S → ℝ) (active : S → I → Bool) (i : I) (a : ℝ)
    (hw : law w) (ha : (∑ s, if active s i then w s else 0) = a)
    (f : Bool → K → ℝ) (z : I → K) :
    avg w (fun s => single active i f (s,z)) = start a f (z i) := by
  have h (s : S) : single active i f (s,z) =
      if active s i then f true (z i) else f false (z i) := by
    unfold single
    cases active s i <;> simp
  simp_rw [h]
  exact avg_bool w _ _ hw ha _ _

theorem reduce_step (w : S → ℝ) (active : S → I → Bool) (a q b : ℝ)
    (P : K → K → ℝ) (hw : law w) (hs : ∀ s, law (weights q active s))
    (ha : ∀ i, (∑ s, if active s i then w s else 0) = a) (hp : ∀ k, law (P k))
    (i : I) (f : Bool → K → ℝ) (x : Full S I K) :
    globalStep w active q b P (single active i f) x =
      single active i (step a q b P f) x := by
  let t := active x.1 i
  let z := x.2
  let g (j : I) := avg (P (z j)) (fun y => refresh a b f t (Function.update z j y i))
  have h : globalStep w active q b P (single active i f) x = avg (weights q active x.1) g := by
    simp only [globalStep,project w active i a hw (ha i)]
    rfl
  have diff (j : I) (ne : j ≠ i) : g j = refresh a b f t (z i) := by
    simp only [g,Function.update_of_ne ne.symm,avg_const _ (hp _)]
  have hit : g i = avg (P (z i)) (refresh a b f t) := by
    simp [g]
  rw [h,pick_one _ g i _ (hs _) diff,hit]
  change mix (if t then q else 0) _ _ = step a q b P f t (z i)
  cases t <;> simp [step,mix]

theorem reduce_chain (w : S → ℝ) (active : S → I → Bool) (a q b : ℝ)
    (P : K → K → ℝ) (hw : law w) (hs : ∀ s, law (weights q active s))
    (ha : ∀ i, (∑ s, if active s i then w s else 0) = a) (hp : ∀ k, law (P k))
    (i : I) (g : K → ℝ) (n : ℕ) :
    chain (globalStep w active q b P) (fun x => g (x.2 i)) n =
      single active i (tag a q b P g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,tag,ih]
    exact funext (reduce_step w active a q b P hw hs ha hp i _)

theorem add_counts (w : S → ℝ) (active : S → I → Bool) (q b : ℝ)
    (P : K → K → ℝ) (f : I → Full S I K → ℝ) (x : Full S I K) :
    globalStep w active q b P (fun z => ∑ j, f j z) x =
      ∑ j, globalStep w active q b P (f j) x := by
  have mix_sum (l r : I → ℝ) : mix b (∑ i, l i) (∑ i, r i) = ∑ i, mix b (l i) (r i) := by
    rw [mix,mul_sum,mul_sum,← sum_add_distrib]
    rfl
  simp only [globalStep,avg_sum,mix_sum]

theorem tag_total (w : S → ℝ) (active : S → I → Bool) (a q b : ℝ)
    (P : K → K → ℝ) (hw : law w) (hs : ∀ s, law (weights q active s))
    (ha : ∀ i, (∑ s, if active s i then w s else 0) = a) (hp : ∀ k, law (P k))
    (g : K → ℝ) (n : ℕ) (k : K) :
    avg w (fun s => chain (globalStep w active q b P)
      (countValue g) n (s,fun _ => k)) =
      Fintype.card I * perSite a q b P g n k := by
  let T := globalStep w active q b P
  have eq : chain T (countValue g) n =
      fun z => ∑ i, chain T (fun x => g (x.2 i)) n z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [chain,ih]
      exact funext fun x => add_counts w active q b P
        (fun i => chain T (fun y => g (y.2 i)) n) x
  unfold T at eq
  simp only [eq,avg_sum,reduce_chain w active a q b P hw hs ha hp]
  simp only [project w active _ a hw (ha _),sum_const,card_univ,nsmul_eq_mul,perSite]

end DoubleHits
