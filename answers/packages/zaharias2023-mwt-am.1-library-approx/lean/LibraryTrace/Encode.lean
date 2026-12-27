module
public import LibraryTrace.Definitions
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

private lemma diagonal_count {m : ℕ} (P Q : Fin m → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ a : Fin m, ∑ b : Fin m, if coincides
      (if P a then some a.val else none) (if Q b then some b.val else none) then 1 else 0) =
    ∑ a : Fin m, if P a ∧ Q a then 1 else 0 := by
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp,hq,coincides]
  · intro b _ ne
    apply ite_eq_right
    rintro ⟨r,ha,hb⟩
    split_ifs at ha hb
    simp only [Option.some.injEq] at ha hb
    exact ne (Fin.ext (hb.trans ha.symm))

private lemma endpoints_count {V : Type} [Fintype V] [DecidableEq V] (row : V → ℕ) (n : V × V → ℕ)
    (ordered : ∀ e, 0 < n e → row e.1 < row e.2)
    (u v : V) (lt : row u < row v) :
    (∑ a : (Σ e : V × V, Fin (n e)),
      if (u = a.1.1 ∨ u = a.1.2) ∧ (v = a.1.1 ∨ v = a.1.2) then 1 else 0) =
      n (u,v) := by
  rw [Fintype.sum_sigma, sum_eq_single_of_mem (u,v) (mem_univ _)]
  · simp
  · intro e _ ne
    apply sum_eq_zero
    intro a _
    apply ite_eq_right
    have he := ordered e (Nat.zero_lt_of_lt a.isLt)
    rintro ⟨hu|hu,hv|hv⟩
    · exact lt.ne (congrArg row (hu.trans hv.symm))
    · exact ne (Prod.ext hu.symm hv.symm)
    · exact (not_lt.mpr lt.le) (by rwa [hu,hv])
    · exact lt.ne (congrArg row (hu.trans hv.symm))

theorem one_backbone_representation {k : ℕ} {width : Layout k}
    (weights : Weights width) :
    ∃ backbone : Backbone width, ∀ i j x y, i < j →
      contribution backbone i j x y = weights i j x y := by
  let V := Σ i : Fin k, Fin (width i)
  let n (e : V × V) := if e.1.1 < e.2.1 then weights e.1.1 e.2.1 e.1.2 e.2.2 else 0
  have ord (e : V × V) (hp : 0 < n e) : e.1.1 < e.2.1 := by
    by_contra he
    simp [n,he] at hp
  let E := Σ e : V × V, Fin (n e)
  let m := Fintype.card E
  let idx : Fin m ≃ E := (Fintype.equivFin E).symm
  let hit (i : Fin k) (x : Fin (width i)) (a : Fin m) : Prop :=
    (⟨i,x⟩ : V) = (idx a).1.1 ∨ (⟨i,x⟩ : V) = (idx a).1.2
  let slot (i : Fin k) (a : Fin m) (x : Fin (width i)) :=
    if hit i x a then some a.val else none
  have unique (i : Fin k) (a : Fin m) (x y : Fin (width i))
      (hx : hit i x a) (hy : hit i y a) : x = y := by
    have ht := ord (idx a).1 (Nat.zero_lt_of_lt (idx a).2.isLt)
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact eq_of_heq (Sigma.mk.inj (hx.trans hy.symm)).2
    · rw [← hx, ← hy] at ht
      exact (lt_irrefl i ht).elim
    · rw [← hx, ← hy] at ht
      exact (lt_irrefl i ht).elim
    · exact eq_of_heq (Sigma.mk.inj (hx.trans hy.symm)).2
  refine ⟨⟨fun _ => m, slot, ?_⟩, ?_⟩
  · intro i a x y p q lt hx hy
    unfold slot at hx hy
    split_ifs at hx hy with h₁ h₂
    exact (lt.ne (unique i a x y h₁ h₂)).elim
  · intro i j x y lt
    change (∑ a : Fin m, ∑ b : Fin m, if coincides (slot i a x) (slot j b y)
      then 1 else 0) = _
    unfold slot
    rw [diagonal_count (hit i x) (hit j y)]
    let u : V := ⟨i,x⟩
    let v : V := ⟨j,y⟩
    have hcount := endpoints_count (fun z : V => z.1.val) n ord u v lt
    rw [← idx.sum_comp] at hcount
    exact hcount.trans (ite_eq_left lt)

end LibraryTrace
