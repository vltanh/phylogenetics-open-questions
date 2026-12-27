module
public import BNNICertificates.Defs
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

namespace Elim
variable {I J : Type}

def copies (l : List I) : ℕ → List I
  | 0 => []
  | n+1 => l ++ copies l n

theorem copies_sum {R : Type} [Ring R] (l : List I) (k : ℕ) (f : I → R) :
    ((copies l k).map f).sum = k * (l.map f).sum := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,List.map_append,List.sum_append,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem copies_mem {l : List I} (k : ℕ) {x : I} (hx : x ∈ copies l k) : x ∈ l := by
  induction k with
  | zero => simp [copies] at hx
  | succ k ih =>
    rw [copies,List.mem_append] at hx
    exact hx.elim id ih

def coeff (A : I → J → ℤ) (l : List I) (j : J) := (l.map (fun i => A i j)).sum

def total (A : I → J → ℤ) (b : I → ℝ) (U : Finset J) (x : J → ℝ) (l : List I) :=
  (l.map b).sum + ∑ j ∈ U, (coeff A l j : ℝ) * x j

def combine (p q : List I) (k r : ℕ) := copies p k ++ copies q r

theorem combine_coeff (A : I → J → ℤ) (p q : List I) (k r : ℕ) (j : J) :
    coeff A (combine p q k r) j = k * coeff A p j + r * coeff A q j := by
  simp only [combine,coeff,List.map_append,List.sum_append,copies_sum]

theorem combine_total (A : I → J → ℤ) (b : I → ℝ) (U : Finset J) (x : J → ℝ)
    (p q : List I) (k r : ℕ) :
    total A b U x (combine p q k r) =
      k * total A b U x p + r * total A b U x q := by
  have h (f : I → ℝ) : ((combine p q k r).map f).sum =
      k * (p.map f).sum + r * (q.map f).sum := by
    simp only [combine,List.map_append,List.sum_append,copies_sum]
  simp only [total,h,combine_coeff,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_mul,mul_add,mul_assoc,sum_add_distrib,mul_sum]
  ring

theorem interval (S : Finset I) (a b : I → ℝ)
    (free : ∀ i ∈ S, 0 ≤ a i → b i ≤ 0)
    (pair : ∀ i ∈ S, ∀ j ∈ S, a i < 0 → 0 < a j → a j * b i + -a i * b j ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i ∈ S, b i + a i * t ≤ 0 := by
  let L := S.filter fun i => a i < 0
  let f := fun i => b i / (- a i)
  let H := insert (0 : ℝ) (L.image f)
  obtain ⟨t,ht,top⟩ := H.exists_max_image id ⟨0,mem_insert_self _ _⟩
  have t0 : 0 ≤ t := top 0 (mem_insert_self _ _)
  refine ⟨t,t0,?_⟩
  intro i hi
  rcases lt_trichotomy (a i) 0 with neg|eq|pos
  · have le : b i / (-a i) ≤ t :=
      top (f i) (mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨hi,neg⟩)))
    linarith [(div_le_iff₀ (neg_pos.mpr neg)).mp le]
  · rw [eq,zero_mul,add_zero]
    exact free _ hi eq.ge
  rcases mem_insert.mp ht with rfl|hm
  · simpa using free _ hi pos.le
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  obtain ⟨hj,neg⟩ := mem_filter.mp hj
  have h := pair j hj i hi neg pos
  unfold f
  rw [← mul_div_assoc,← le_neg_iff_add_nonpos_left,div_le_iff₀ (neg_pos.mpr neg)]
  linarith

end Elim
end BNNICertificates
