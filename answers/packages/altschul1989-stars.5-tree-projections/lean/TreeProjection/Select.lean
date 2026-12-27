module
public import TreeProjection.Grid
public import TreeProjection.Packing
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

theorem glue (S : I → Finset E) (adj : E → E → Prop) (code : E → I → ℝ)
    (path : connected S adj) (pick : I → E) (hit : ∀ i, pick i ∈ S i) :
    agrees S adj code ↔ ∀ i e, e ∈ S i → code e i = code (pick i) i := by
  constructor
  · intro h i e he
    have walk := path i e (pick i) he (hit i)
    suffices ∀ b, Relation.ReflTransGen (fun a b => a ∈ S i ∧ b ∈ S i ∧ adj a b) e b →
        code e i = code b i from this _ walk
    intro b chain
    induction chain with
    | refl => rfl
    | tail _ step ih => exact ih.trans (h i _ _ step.1 step.2.1 step.2.2)
  · intro h i e f he hf _
    exact (h i e he).trans (h i f hf).symm

variable [Fintype I]

theorem local_load (S : I → Finset E) (adj : E → E → Prop) (code : E → I → ℝ)
    (path : connected S adj) (pick : I → E) (hit : ∀ i, pick i ∈ S i)
    (localEq : agrees S adj code) (e : E) :
    load S (fun i => code (pick i) i) e = load S (code e) e := by
  apply sum_congr rfl
  intro i _
  by_cases h : e ∈ S i
  · rw [((glue S adj code path pick hit).mp localEq) i e h]
  · simp [h]

theorem once (F : Finset E) (pick : I → E) (hit : ∀ i, pick i ∈ F)
    (g : I → ℝ) : (∑ e ∈ F, ∑ i with pick i = e, g i) = ∑ i, g i := by
  exact sum_fiberwise_of_maps_to (fun i _ => hit i) g

theorem message (feas : I → ℝ → Prop) (base : ℝ) (best : I → ℝ)
    (opt : ∀ i, IsGreatest {x | feas i x} (best i)) :
    IsGreatest (reachablePrice feas base) (base + ∑ i, best i) := by
  refine ⟨⟨best,fun i => (opt i).1,rfl⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact add_le_add le_rfl (sum_le_sum fun i _ => (opt i).2 (hx i))

theorem maximize (R : Finset V) (hR : R.Nonempty) (feas : V → I → ℝ → Prop)
    (base : V → ℝ) (best : V → I → ℝ)
    (opt : ∀ r ∈ R, ∀ i, IsGreatest {x | feas r i x} (best r i)) :
    ∃ r ∈ R, IsGreatest {v | ∃ s ∈ R, v ∈ reachablePrice (feas s) (base s)}
      (base r + ∑ i, best r i) := by
  obtain ⟨r,h,maxim⟩ := exists_max_image R (fun s => base s + ∑ i, best s i) hR
  refine ⟨r,h,⟨r,h,(message _ _ _ (opt r h)).1⟩, ?_⟩
  rintro v ⟨s,hs,t⟩
  exact ((message _ _ _ (opt s hs)).2 t).trans (maxim s hs)

theorem lazy_optimal (D U : I → ℝ) (feas : (I → ℝ) → Prop)
    (nn : ∀ z, feas z → ∀ i, 0 ≤ z i) (bound : ∀ i, D i ≤ U i)
    (y : I → ℝ) (ok : feas y)
    (win : ∀ z, feas z → (∑ i, z i * U i) ≤ ∑ i, y i * U i)
    (known : ∀ i, y i ≠ 0 → D i = U i) :
    IsGreatest {v | ∃ z, feas z ∧ v = ∑ i, z i * D i} (∑ i, y i * D i) := by
  refine ⟨⟨y,ok,rfl⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (nn z hz i)).trans
    ((win z hz).trans (le_of_eq (sum_congr rfl ?_)))
  intro i _
  by_cases h : y i = 0
  · simp [h]
  · rw [known i h]

theorem target (U : ℝ) (lo : I → ℝ) (t : I) (z w : I → ℝ)
    (eq : z t = w t) (pos : 0 < z t) (win : Aux lo w t ≤ Aux lo z t) :
    (U - Aux lo z t) / z t ≤ (U - Aux lo w t) / w t := by
  rw [← eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_left win U) pos.le

end TreeProjection
