module
public import ClockRegions.Independent
public import ClockRegions.Product
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]

theorem product_support (A : ∀ i, Family (D i)) (r : I → ℝ)
    (g : ∀ i, D i → ℝ) (pos : ∀ i x, 0 < g i x)
    (sup : ∀ i, supported (A i) (g i) (r i))
    (p : (∀ i, D i) → ℝ) (hp : p ∈ closure (convexHull ℝ (products A))) :
    expect p (fun x => ∏ i, g i (x i)) ≤ ∏ i, r i := by
  refine extend_expect (products A) _ _ ?_ p hp
  rintro _ ⟨q,hq,rfl⟩
  rw [tensor_expect]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun x _ =>
    mul_nonneg (((A i).valid _ (hq i)).1 x) (pos i x).le) (fun i _ => sup i _ (hq i))

theorem factor (A B : ∀ i, Family (D i)) (r : I → ℝ)
    (each : ∀ i, AffBound (A i) (B i) (r i))
    (p q : (∀ i, D i) → ℝ) (hp : law p) (hq : law q)
    (ha : p ∈ closure (convexHull ℝ (products A)))
    (hb : q ∈ closure (convexHull ℝ (products B))) : affinity p q ≤ ∏ i, r i := by
  have hc : Continuous (fun ε : ℝ => ∏ i, (r i + ε)) := by fun_prop
  have lim : Tendsto (fun ε : ℝ => ∏ i, (r i + ε)) (𝓝[>] 0) (𝓝 (∏ i, r i)) := by
    simpa only [add_zero] using (hc.continuousWithinAt
      (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose g h ag bh pos using fun i => certificates (A i) (B i) (r i) ε (each i) (Set.mem_Ioi.mp hε)
  have pg := fun i x => (pos i x).1
  have ph (i : I) (x : D i) : 0 < h i x :=
    pos_of_mul_pos_right (by rw [(pos i x).2];norm_num) (pg i x).le
  apply dual_bound p q (fun x => ∏ i, g i (x i)) (fun x => ∏ i, h i (x i)) hp hq _
    _ (product_support A _ g pg ag p ha) (product_support B _ h ph bh q hb)
  intro x
  refine ⟨prod_pos (fun i _ => pg i _),?_⟩
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => (pos i (x i)).2

theorem attain_product (A B : ∀ i, Family (D i)) (r : I → ℝ)
    (attain : ∀ i, ∃ p ∈ (A i).laws, ∃ q ∈ (B i).laws, affinity p q = r i) :
    ∃ p ∈ products A, ∃ q ∈ products B, affinity p q = ∏ i, r i := by
  choose p hp q hq eq using attain
  refine ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,?_⟩
  rw [tensor_affinity p q (fun i => (A i).valid _ (hp i)) (fun i => (B i).valid _ (hq i))]
  exact prod_congr rfl fun i _ => eq i

end ClockRegions
