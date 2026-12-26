module
public import RMNetwork.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

private lemma span_stabilizes {S : Type} [Fintype S]
    (U : ℕ → Submodule ℝ (S → ℝ)) (h : Monotone U) :
    ∃ d ≤ Fintype.card S, U (d+1) = U d := by
  by_contra! strict
  have dim (m : ℕ) (hm : m ≤ Fintype.card S + 1) : m ≤ Module.finrank ℝ (U m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have proper : U m < U (m+1) :=
        lt_of_le_of_ne (h m.le_succ) (Ne.symm (strict m (by omega)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt proper))
  have impossible := (dim _ le_rfl).trans (Submodule.finrank_le _)
  rw [Module.finrank_pi] at impossible
  omega

private lemma recover_preimage {S : Type} [Fintype S]
    (U : Submodule ℝ (S → ℝ)) (T : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (inv : Function.Injective T) (stable : ∀ g ∈ U, T g ∈ U)
    (g : S → ℝ) (hg : T g ∈ U) : g ∈ U := by
  have sub : U.map T ≤ U := Submodule.map_le_iff_le_comap.mpr (fun {z} hz => stable z hz)
  have eq : U.map T = U := Submodule.eq_of_le_of_finrank_eq sub
    (U.equivMapOfInjective T inv).finrank_eq.symm
  rw [← eq] at hg
  obtain ⟨z, hz, e⟩ := Submodule.mem_map.mp hg
  rwa [← inv e]

private lemma restrict_emission {Ω S : Type} [Fintype Ω] [Fintype S]
    (E : S → Ω → ℝ) (U : Submodule ℝ (S → ℝ))
    (diag : ∀ a g, g ∈ U → (fun i => E i a * g i) ∈ U)
    (x : Ω → ℝ) (g : S → ℝ) (hg : g ∈ U) :
    (fun i => if E i = x then g i else 0) ∈ U := by
  have cut (A : Finset S) : ∃ z ∈ U,
      (∀ i, E i = x → z i = g i) ∧ (∀ i ∈ A, E i ≠ x → z i = 0) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨g, hg, fun _ _ => rfl, by simp⟩
    | @insert j A _ ih =>
      obtain ⟨z, hz, keep, kill⟩ := ih
      by_cases hj : E j = x
      · refine ⟨z, hz, keep, ?_⟩
        intro i hi ne
        rcases mem_insert.mp hi with rfl | h
        · exact (ne hj).elim
        · exact kill i h ne
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hj
      let v := (x a - E j a)⁻¹ • ((fun i => E i a * z i) - E j a • z)
      have hv : v ∈ U := U.smul_mem _ (U.sub_mem (diag a z hz) (U.smul_mem _ hz))
      have eval (i : S) : v i = (x a - E j a)⁻¹ * ((E i a - E j a) * z i) := by
        simp [v, sub_mul]
      refine ⟨v, hv, ?_, ?_⟩
      · intro i hi
        rw [eval, hi, inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm ha)), keep i hi]
      · intro i hi ne
        rw [eval]
        rcases mem_insert.mp hi with rfl | h
        · simp
        · simp [kill i h ne]
  obtain ⟨z,hz,keep,kill⟩ := cut univ
  have eq : (fun i => if E i = x then g i else 0) = z := by
    funext i
    split
    · next h => exact (keep i h).symm
    · next h => exact (kill i (mem_univ i) h).symm
  rwa [eq]

theorem hidden_identification {Ω S : Type} [Fintype Ω] [Fintype S]
    (E : S → Ω → ℝ) (T : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (L : (S → ℝ) →ₗ[ℝ] ℝ) (f : List Ω → S → ℝ)
    (total : ∀ i, ∑ a, E i a = 1)
    (inv : Function.Injective T)
    (start : f [] = 1)
    (step : ∀ a w, f (a :: w) = T (fun i => E i a * f w i))
    (zero : ∀ w, w.length ≤ Fintype.card S → L (f w) = 0)
    (x y : Ω → ℝ) :
    L (fun i => if E i = x then 1 else 0) = 0 ∧
    L (fun i => if E i = x then T (fun j => if E j = y then 1 else 0) i else 0) = 0 := by
  let W (m : ℕ) := {v : S → ℝ | ∃ w : List Ω, w.length ≤ m ∧ f w = v}
  let U (m : ℕ) := Submodule.span ℝ (W m)
  have mono : Monotone U := by
    intro m n h
    apply Submodule.span_mono
    rintro v ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans h, rfl⟩
  obtain ⟨d, hd, eq⟩ := span_stabilizes U mono
  have one : (1 : S → ℝ) ∈ U d :=
    Submodule.subset_span (s := W d) ⟨[], Nat.zero_le _, start⟩
  have ker : U d ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro v ⟨w, hw, rfl⟩
    exact LinearMap.mem_ker.mpr (zero w (hw.trans hd))
  have recur (a : Ω) (g : S → ℝ) (hg : g ∈ U d) :
      T (fun i => E i a * g i) ∈ U d := by
    let D := LinearMap.mulLeft ℝ (fun i => E i a)
    have sub : U d ≤ (U d).comap (T.comp D) := by
      apply Submodule.span_le.mpr
      rintro v ⟨w, hw, rfl⟩
      change T (fun i => E i a * f w i) ∈ U d
      rw [← step, ← eq]
      exact Submodule.subset_span (s := W (d+1)) ⟨a :: w, Nat.succ_le_succ hw, rfl⟩
    exact sub hg
  have stable (g : S → ℝ) (hg : g ∈ U d) : T g ∈ U d := by
    have h : ∑ a, (fun i => E i a * g i) = g := by
      funext i
      rw [Finset.sum_apply i univ (fun (a : Ω) (j : S) => E j a * g j), ← sum_mul, total, one_mul]
    have hs := (U d).sum_mem (t := univ) (fun a _ => recur a g hg)
    rwa [← map_sum, h] at hs
  have diag (a : Ω) (g : S → ℝ) (hg : g ∈ U d) : (fun i => E i a * g i) ∈ U d :=
    recover_preimage _ _ inv stable _ (recur a g hg)
  have cell (z : Ω → ℝ) : (fun i => if E i = z then 1 else 0) ∈ U d :=
    restrict_emission E (U d) diag z 1 one
  exact ⟨LinearMap.mem_ker.mp (ker (cell x)), LinearMap.mem_ker.mp
    (ker (restrict_emission E (U d) diag x _ (stable _ (cell y))))⟩

end RMNetwork
