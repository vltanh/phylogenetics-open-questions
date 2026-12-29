module
public import HogewegCycle.Rules
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

theorem lower {α : Type} [DecidableEq α] {l : List (Finset α)} {c : ℕ}
    (h : Completion l c) : ∃ s : Finset α, s.card ≤ c+1 ∧ hits s l := by
  induction h with
  | root t ne =>
    obtain ⟨x,hx⟩ := ne
    exact ⟨{x},by simp,by simpa [hits] using hx⟩
  | @shared a b r c _ _ ih =>
    obtain ⟨s,sz,all⟩ := ih
    obtain ⟨x,hx,h⟩ := all _ (List.mem_cons_self ..)
    refine ⟨s,sz,?_⟩
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl|rfl|ht
    · exact ⟨x,hx,(mem_inter.mp h).1⟩
    · exact ⟨x,hx,(mem_inter.mp h).2⟩
    · exact all _ (List.mem_cons_of_mem _ ht)
  | @distinct a b r c ha hb _ _ ih =>
    obtain ⟨s,sz,all⟩ := ih
    obtain ⟨x,hx,h⟩ := all _ (List.mem_cons_self ..)
    have p : ∃ y, (x ∈ a ∧ y ∈ b) ∨ (y ∈ a ∧ x ∈ b) := by
      rcases mem_union.mp h with m|m
      · exact ⟨hb.choose,.inl ⟨m,hb.choose_spec⟩⟩
      · exact ⟨ha.choose,.inr ⟨ha.choose_spec,m⟩⟩
    obtain ⟨y,hy⟩ := p
    refine ⟨insert y s,by have := card_insert_le y s; omega,?_⟩
    have x' : x ∈ insert y s := mem_insert_of_mem hx
    have y' := mem_insert_self y s
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl|rfl|ht
    · exact hy.elim (fun u => ⟨x,x',u.1⟩) (fun u => ⟨y,y',u.1⟩)
    · exact hy.elim (fun u => ⟨y,y',u.2⟩) (fun u => ⟨x,x',u.2⟩)
    · obtain ⟨z,hz,zt⟩ := all _ (List.mem_cons_of_mem _ ht)
      exact ⟨z,mem_insert_of_mem hz,zt⟩
  | perm p _ ih =>
    obtain ⟨s,sz,all⟩ := ih
    exact ⟨s,sz,fun t ht => all t (p.mem_iff.mp ht)⟩

theorem upper {α : Type} [DecidableEq α] {l : List (Finset α)} {c : ℕ}
    (h : Completion l c) (z : α) : c ≤ absent z l := by
  induction h with
  | root => exact Nat.zero_le _
  | @shared a b r c _ _ ih =>
    simp only [absent,List.map_cons,List.sum_cons,mem_inter] at *
    split_ifs at * <;> first | omega | tauto
  | @distinct a b r c _ _ hd _ ih =>
    have h : z ∈ a → z ∉ b := fun hz => disjoint_left.mp hd hz
    simp only [absent,List.map_cons,List.sum_cons,mem_union] at *
    split_ifs at * <;> first | omega | tauto
  | perm p _ ih =>
    unfold absent at *
    rw [(p.map _).sum_eq]
    exact ih

theorem localBound (x : List ℕ) (r : ℕ × ℕ) (p q : Pair) (w : ℕ)
    (bound : r.1 ≤ w ∧ w ≤ r.2) :
    (bestCase x r p q).2 + loadCount p x * w ≤
      (bestCase x r p q).1 + loadCount q x * w := by
  unfold bestCase
  dsimp
  split_ifs <;> nlinarith [bound.1,bound.2]

theorem totalBound (cols : List (List ℕ)) (r : List ℕ → ℕ × ℕ) (p q : Pair)
    (w : List ℕ → ℕ) (bound : ∀ x ∈ cols, (r x).1 ≤ w x ∧ w x ≤ (r x).2) :
    let t := cols.map fun x => bestCase x (r x) p q
    (t.map Prod.snd).sum + outcomeScore cols w p ≤ (t.map Prod.fst).sum + outcomeScore cols w q := by
  induction cols with
  | nil => simp [outcomeScore]
  | cons x xs ih =>
    have l := localBound x (r x) p q (w x) (bound _ (List.mem_cons_self ..))
    specialize ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [outcomeScore,List.map_cons,List.sum_cons] at *
    omega

theorem keep {plan : Plan} {f : Forest} {p : Pair} (h : Admissible plan f p) :
    eligible plan f p = true := by
  obtain ⟨w,bound,best⟩ := h
  apply List.all_eq_true.mpr
  intro q hq
  let r := fun x => bounds x (if f.length == 4 then plan ++ [p] else plan)
  have t := totalBound rawColumns r p q w bound
  have v := best q hq
  change survives (rawColumns.map fun x => (x,r x)) p q = true
  simp only [survives,decide_eq_true_eq,List.map_map,Function.comp_def] at *
  omega

theorem keepRun {plan : Plan} {f : Forest} {n : ℕ} (h : Run n plan f) :
    possible n plan f = true := by
  induction h with
  | stop => rfl
  | take hp h _ ih =>
    rw [possible,List.any_eq_true]
    exact ⟨_,hp,Bool.and_eq_true_iff.mpr ⟨keep h,ih⟩⟩

end HogewegCycle
