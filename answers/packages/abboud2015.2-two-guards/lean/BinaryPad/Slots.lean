module
public import BinaryPad.Lower
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter

theorem drop_head (u v x : Word) (m : ℕ) (h : x.Sublist (u ++ v)) (l : u.length ≤ m) :
    (x.drop m).Sublist v := by
  obtain ⟨p,q,rfl,a,b⟩ := List.sublist_append_iff.mp h
  rw [List.drop_append,List.drop_eq_nil_of_le (a.length_le.trans l),List.nil_append]
  exact (List.drop_sublist _ _).trans b

theorem drop_run {c d : Letter} {w z : Word} (h : c ≠ d) (m : ℕ)
    (p : (c::w).Sublist (List.replicate m d ++ z)) : (c::w).Sublist z := by
  induction m with
  | zero => exact p
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,List.sublist_cons_iff] at p
    exact ih (p.resolve_right (by simp [h]))

theorem code_size {α : Type} (M : ℕ) (l : List α) (p : α → Prop) :
    (code M l p).length = M*l.length + hits l p := by
  induction l with
  | nil => simp [code,hits]
  | cons a l ih =>
    change (slot M (p a) ++ code M l p).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ]
    by_cases h : p a <;> simp [slot,hits,h] <;> omega

theorem code_sub {α : Type} (M : ℕ) (l : List α) (p q : α → Prop)
    (h : ∀ a, p a → q a) : (code M l p).Sublist (code M l q) := by
  induction l with
  | nil => exact List.nil_sublist _
  | cons a l ih =>
    have u : (slot M (p a)).Sublist (slot M (q a)) := by
      by_cases e : p a
      · simp [slot,e,h a e]
      simp [slot,e]
    exact u.append ih

theorem code_bound {α : Type} (M : ℕ) (l : List α) (p : α → Prop) :
    (code M l p).length ≤ M*l.length + l.length := by
  rw [code_size]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem code_upper {α : Type} {k : ℕ} (hk : 0 < k) (M : ℕ) (l : List α)
    (p : Fin k → α → Prop) (bound : l.length ≤ M) (x : Word)
    (s : ∀ i, x.Sublist (code M l (p i))) :
    x.length ≤ M*l.length + hits l (fun a => ∀ i, p i a) := by
  induction l generalizing x with
  | nil =>
    have v := s ⟨0,hk⟩
    simp [code] at v
    simp [v]
  | cons a l ih =>
    have g : l.length ≤ M := by simpa using le_trans (Nat.le_succ l.length) bound
    have t (i : Fin k) : x.Sublist (slot M (p i a) ++ code M l (p i)) := s i
    by_cases all : ∀ i, p i a
    · have z := ih g (x.drop (M+1)) (fun i => drop_head _ _ _ _ (t i) (by simp [slot,all i]))
      simp [hits,all,Nat.mul_succ] at z ⊢
      omega
    have z : hits (a::l) (fun a => ∀ i, p i a) = hits l (fun a => ∀ i, p i a) := by
      simp [hits,all]
    rw [z,List.length_cons,Nat.mul_succ]
    cases x with
    | nil => simp
    | cons c x =>
      by_cases first : c = dot
      · obtain ⟨j,b⟩ := not_forall.mp all
        have u := t j
        simp only [slot,b,ite_false,List.nil_append] at u
        have le := (drop_run (by simp [first]) _ u).length_le.trans (code_bound _ _ _)
        omega
      have u (i : Fin k) : ((c::x).drop M).Sublist (code M l (p i)) := by
        apply drop_head (List.replicate M mark) _ _ _ _ (by simp)
        have v := t i
        by_cases m : p i a
        · simp only [slot,m,ite_true,List.cons_append,List.sublist_cons_iff] at v
          exact v.resolve_right (by simp [first])
        simpa only [slot,m,ite_false,List.nil_append] using v
      have r := ih g _ u
      rw [List.length_drop] at r
      omega

end BinaryPad
