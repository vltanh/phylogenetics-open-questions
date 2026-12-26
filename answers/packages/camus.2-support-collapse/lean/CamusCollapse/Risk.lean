module
public import CamusCollapse.Product
public import CamusCollapse.Order
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical


private lemma nn {k : ℕ} (x : Fin k → Option Label) (i : Label) : 0 ≤ counts x i :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem gapTail (k : ℕ) (ρ t g : ℝ) (f : Vector) (i j : Label)
    (hf : distribution f) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hg : 0 ≤ g) (hm : g ≤ gap t f i j) :
    (∑ x : Fin k → Option Label, if gap t (counts x) i j ≤ 0 then mass ρ f x else 0)
      ≤ tailFactor ρ g ^ k := by
  let Z : Vector := fun q =>
    (if q = i then 1 - t else 0) - (if q = j then 1 + t else 0)
  have score (v : Vector) : ∑ q, v q * Z q = gap t v i j := by
    simp [Z, mul_sub, sum_sub_distrib, mul_ite, gap, mul_comm]
  have bd (q : Label) : -(1+t) ≤ Z q ∧ Z q ≤ -(1+t) + 2 := by
    unfold Z
    split_ifs <;> constructor <;> linarith
  simpa only [score] using sampleTail k ρ f Z _ g hf hr hr' bd hg ((score f).symm ▸ hm)

private lemma point {m a b : ℝ} {P : Prop} [Decidable P] (hm : 0 ≤ m)
    (h : 0 < a → 0 < b → P) :
    (if P then 0 else m) ≤ (if a ≤ 0 then m else 0) + (if b ≤ 0 then m else 0) := by
  split_ifs with hp ha hb <;> first | linarith | exact (hp (h (by linarith) (by linarith))).elim

theorem pairRisk (k : ℕ) (ρ t g : ℝ) (f : Vector) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 ≤ g)
    (h₁ : g ≤ gap t f 0 2) (h₂ : g ≤ gap t f 1 2) :
    risk k t ρ f {0, 1} ≤ 2 * tailFactor ρ g ^ k := by
  rw [two_mul]
  have h := add_le_add (gapTail k ρ t g f 0 2 hf hr hr' (by linarith) ht' hg h₁)
    (gapTail k ρ t g f 1 2 hf hr hr' (by linarith) ht' hg h₂)
  rw [← sum_add_distrib] at h
  refine le_trans (sum_le_sum fun x _ => ?_) h
  exact point ((jointLaw k ρ f hf hr hr').1 x)
    fun h₁ h₂ => (pair_iff t _ ht ht' (nn x)).mpr ⟨h₁,h₂⟩

theorem singleRisk (k : ℕ) (ρ t g : ℝ) (f : Vector) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 ≤ g)
    (h₁ : g ≤ f 0 - f 1) (h₂ : g ≤ f 0 - f 2)
    (h₃ : g ≤ -gap t f 1 2) (h₄ : g ≤ -gap t f 2 1) :
    risk k t ρ f {0} ≤ 4 * tailFactor ρ g ^ k := by
  have rev (v : Vector) (i j : Label) : gap (-t) v i j = -gap t v j i := by unfold gap; ring
  have top (v : Vector) (i j : Label) : gap 0 v i j = v i - v j := by simp [gap]
  have h := add_le_add
    (add_le_add (gapTail k ρ 0 g f 0 1 hf hr hr' (by norm_num) zero_le_one hg (by rwa [top]))
      (gapTail k ρ 0 g f 0 2 hf hr hr' (by norm_num) zero_le_one hg (by rwa [top])))
    (add_le_add (gapTail k ρ (-t) g f 2 1 hf hr hr' (by linarith) (by linarith) hg (by rwa [rev]))
      (gapTail k ρ (-t) g f 1 2 hf hr hr' (by linarith) (by linarith) hg (by rwa [rev])))
  simp only [← sum_add_distrib, rev, top] at h
  refine le_trans ?_ (le_trans h (by linarith))
  refine sum_le_sum fun x _ => ?_
  have hm := (jointLaw k ρ f hf hr hr').1 x
  rw [single_iff t _ ht ht' (nn x)]
  unfold single
  simp only [neg_nonpos, sub_nonpos]
  split_ifs <;> first | linarith | grind

end CamusCollapse
