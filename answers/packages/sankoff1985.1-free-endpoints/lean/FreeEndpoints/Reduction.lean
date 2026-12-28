module
public import FreeEndpoints.Optimum
public import FreeEndpoints.Data
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FreeEndpoints
open Finset
open scoped Classical

variable {r : ℕ}

theorem inf_add_test {ι : Type} (s : Finset ι) (f : ι → Cost) (z c : Cost) :
    z ≤ s.inf f + c ↔ ∀ i ∈ s, z ≤ f i + c := by
  constructor
  · intro h i hi
    exact h.trans (add_le_add (inf_le hi) le_rfl)
  · intro h
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,eq⟩ := exists_mem_eq_inf s hs f
      rw [eq]
      exact h i hi
    · simp [not_nonempty_iff_eq_empty.mp hs]

theorem inside_iff (q p : Arc) : q ∈ inners p ↔ inside q p := by
  constructor
  · simp only [inners,mem_image,mem_filter,mem_product,mem_Ioo,Prod.exists]
    rintro ⟨a,b,⟨⟨⟨ha,_⟩,⟨_,hb⟩⟩,h⟩,rfl⟩
    exact ⟨ha,h,hb⟩
  · intro h
    exact mem_image.mpr ⟨(q.left,q.right),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ioo.mpr ⟨h.1,h.2.1.trans h.2.2⟩,mem_Ioo.mpr
        ⟨h.1.trans h.2.1,h.2.2⟩⟩,h.2.1⟩,rfl⟩

theorem contraction (v : Tables r) (ts : List (Fin r)) (uniq : ts.Nodup)
    (x : Box r) (z c : Cost) :
    z ≤ contract v ts x + c ↔
    ∀ y : Box r, (∀ t ∈ ts, inside (y t) (x t)) →
      (∀ t ∉ ts, y t = x t) →
      z ≤ v.G2 (fun t => (y t).left) (fun t => (y t).right) +
        (∑ t ∈ ts.toFinset, v.wrapper t (x t) (y t).left (y t).right) + c := by
  induction ts generalizing x c with
  | nil =>
    simp only [contract, List.not_mem_nil, not_false_eq_true, IsEmpty.forall_iff,
      forall_const, List.toFinset_nil, sum_empty, add_zero]
    exact ⟨fun h y e => funext e ▸ h, fun h => h x (fun _ => rfl)⟩
  | cons t ts ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp uniq
    have rewriteSum (q : Arc) (y : Box r) :
        (∑ u ∈ ts.toFinset, v.wrapper u (Function.update x t q u) (y u).left (y u).right) =
        ∑ u ∈ ts.toFinset, v.wrapper u (x u) (y u).left (y u).right := by
      apply sum_congr rfl
      intro u hu
      have ne : u ≠ t := by rintro rfl; exact fresh (List.mem_toFinset.mp hu)
      rw [Function.update_of_ne ne]
    rw [contract,inf_add_test]
    simp only [add_assoc,ih nd,rewriteSum,inside_iff,List.toFinset_cons,
      sum_insert (by simpa using fresh : t ∉ ts.toFinset)]
    constructor
    · intro h y valid same
      have rest (u) (hu : u ∈ ts) : inside (y u) (Function.update x t (y t) u) := by
        have ne : u ≠ t := by rintro rfl; contradiction
        rw [Function.update_of_ne ne]
        exact valid u (by simp [hu])
      have eq (u) (hu : u ∉ ts) : y u = Function.update x t (y t) u := by
        by_cases he : u = t
        · simp [he]
        · rw [Function.update_of_ne he]
          exact same u (by simp [he,hu])
      have hh := h (y t) (valid t (by simp)) y rest eq
      convert hh using 1
      ac_rfl
    · intro h q hq y valid same
      have yt : y t = q := by simpa using same t fresh
      have form (u) (hu : u ∈ t :: ts) : inside (y u) (x u) := by
        rcases List.mem_cons.mp hu with rfl|mem
        · exact yt.symm ▸ hq
        · have ne : u ≠ t := by rintro rfl; contradiction
          simpa [Function.update_of_ne ne] using valid u mem
      have eq (u) (hu : u ∉ t :: ts) : y u = x u := by
        simp at hu
        rw [same u hu.2,Function.update_of_ne hu.1]
      have hh := h y form eq
      rw [yt] at hh
      convert hh using 1
      ac_rfl

end FreeEndpoints
