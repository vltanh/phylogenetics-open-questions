module
public import LibraryTrace.Mass
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

private lemma unit_pair {k : ℕ} {width : Layout k} (i j : Fin k)
    (x : Fin (width i)) (y : Fin (width j)) (h : i < j) :
    ∃ B : Backbone width,
      (∀ u v a b, u < v → contribution B u v a b =
        if i = u ∧ j = v ∧ x.val = a.val ∧ y.val = b.val then 1 else 0) ∧
      (∑ u, B.count u) = 2 ∧ (∀ u, B.count u ≤ 1) ∧
      (∀ u r a, ∃ p, B.slot u r a = some p) := by
  let count (u : Fin k) := if u = i then 1 else if u = j then 1 else 0
  let f (u : Fin k) (t : ℕ) :=
    if u = i then 2*(t+y.val) else 2*(t+x.val) + (if t = y.val then 0 else 1)
  have mono (u : Fin k) : StrictMono (f u) := by
    intro a b lt
    unfold f
    split_ifs <;> omega
  let B : Backbone width := {
    count := count
    slot := fun u _ a => some (f u a.val)
    increasing := by
      intro u r a b p q lt ha hb
      rw [← Option.some.inj ha, ← Option.some.inj hb]
      exact mono u (Fin.lt_def.mp lt) }
  refine ⟨B, ?_, ?_, ?_, fun _ _ _ => ⟨_, rfl⟩⟩
  · intro u v a b lt
    have eq : contribution B u v a b = count u * (count v *
        (if f u a.val = f v b.val then 1 else 0)) := by
      simp [contribution,B,coincides,eq_comm]
    rw [eq]
    by_cases hi : i = u
    · subst u
      by_cases hj : j = v
      · subst v
        have hit : f i a.val = f j b.val ↔ x.val = a.val ∧ y.val = b.val := by
          simp only [f,ite_eq_left rfl, ite_eq_right h.ne']
          split_ifs <;> omega
        simp [count,h.ne',hit]
      · simp [count,lt.ne',hj,Ne.symm hj]
    · by_cases hj : u = j
      · subst u
        simp [count,lt.ne',(h.trans lt).ne',h.ne]
      · simp [count,hi,Ne.symm hi,hj]
  · have split (u : Fin k) : count u = (if u = i then 1 else 0) + (if u = j then 1 else 0) := by
      unfold count
      split_ifs <;> omega
    change ∑ u, count u = 2
    simp [split, sum_add_distrib]
  · intro u
    change count u ≤ 1
    unfold count
    split_ifs <;> decide

theorem pair_library_representation {k : ℕ} {width : Layout k} (w : Weights width) :
    ∃ lib : Fin (mass w) → Backbone width,
      (∀ i j x y, i < j → libraryWeights lib i j x y = w i j x y) ∧
      (∀ b, (∑ i, (lib b).count i) = 2) ∧
      (∀ b i, (lib b).count i ≤ 1) ∧
      (∀ b i a x, ∃ p, (lib b).slot i a x = some p) := by
  let V := Σ i : Fin k, Fin (width i)
  let n (e : V × V) := if e.1.1 < e.2.1 then w e.1.1 e.2.1 e.1.2 e.2.2 else 0
  let E := Σ e : V × V, Fin (n e)
  have card : Fintype.card E = mass w := by
    simp only [E,V,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_prod_type,Fintype.sum_sigma,
      n,mass]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases lt : i < j <;> simp [lt]
  let idx : Fin (mass w) ≃ E := (Fintype.equivFinOfCardEq card).symm
  have lt (a : E) : a.1.1.1 < a.1.2.1 := by
    have pos := Nat.zero_lt_of_lt a.2.isLt
    by_contra h
    simp [n,h] at pos
  choose B score count one slots using
    fun a : E => unit_pair a.1.1.1 a.1.2.1 a.1.1.2 a.1.2.2 (lt a)
  refine ⟨fun b => B (idx b), ?_, fun b => count _, fun b => one _, fun b => slots _⟩
  intro i j x y hij
  change (∑ a, contribution (B (idx a)) i j x y) = _
  rw [idx.sum_comp (fun e => contribution (B e) i j x y)]
  let edge : V × V := (⟨i,x⟩,⟨j,y⟩)
  rw [Fintype.sum_sigma, sum_eq_single_of_mem edge (mem_univ _)]
  · simp [score,edge,n,hij]
  · rintro ⟨⟨u,a⟩,⟨v,b⟩⟩ _ ne
    apply sum_eq_zero
    intro l _
    rw [score _ _ _ _ _ hij]
    apply ite_eq_right
    change ¬(u=i ∧ v=j ∧ a.val = x.val ∧ b.val = y.val)
    rintro ⟨rfl,rfl,ea,eb⟩
    exact ne (by simp [edge, Fin.ext ea, Fin.ext eb])

end LibraryTrace
