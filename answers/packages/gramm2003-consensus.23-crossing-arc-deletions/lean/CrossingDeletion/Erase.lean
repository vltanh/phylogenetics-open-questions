module
public import CrossingDeletion.Runs
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


theorem Valid.without (h : Valid s) (es) : Valid (removeArcs s es) := by
  refine ⟨h.1,fun _ _ e => h.2.1 e.1,?_⟩
  intro p hp i hi j hj a b
  exact h.2.2 p hp i hi j hj (a.imp And.left And.left) (b.imp And.left And.left)

theorem arc_after (a : List ℕ) (s : Word) : (a.foldl CrossingDeletion.drop s).arc = s.arc := by
  induction a generalizing s with
  | nil => rfl
  | cons x l ih => exact ih (drop s x)

theorem letter_after (a : List ℕ) (s : Word) : (a.foldl CrossingDeletion.drop s).letter = s.letter := by
  induction a generalizing s with
  | nil => rfl
  | cons x l ih => exact ih (drop s x)

theorem Valid.after (h : Valid s) (a : List ℕ) : Valid (a.foldl CrossingDeletion.drop s) := by
  induction a generalizing s with
  | nil => exact h
  | cons x l ih => exact ih (h.drop x)

theorem after_mem (h : Valid s) :
    i ∈ (a.foldl CrossingDeletion.drop s).pos ↔ i ∈ s.pos ∧ i ∉ a := by
  induction a generalizing s with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons,ih (h.drop x)]
    simp only [drop,h.nd.mem_erase_iff,List.mem_cons,not_or]
    tauto

theorem after_len (h : Valid s) (nd : a.Nodup) (sub : a ⊆ s.pos) :
    (a.foldl CrossingDeletion.drop s).pos.length + a.length = s.pos.length := by
  induction a generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have h1 : x ∈ s.pos := sub (List.mem_cons_self ..)
    have h2 : l ⊆ (drop s x).pos := fun i hi =>
      h.nd.mem_erase_iff.mpr ⟨fun e => ne (e ▸ hi),sub (List.mem_cons_of_mem x hi)⟩
    have r := ih (h.drop x) nd h2
    have := List.length_pos_of_mem h1
    rw [List.foldl_cons,List.length_cons]
    change _ = (s.pos.erase x).length at r
    rw [List.length_erase_of_mem h1] at r
    omega

theorem Nested.after (n : Nested s) (h : Valid s) (a : List ℕ) :
    Nested (a.foldl CrossingDeletion.drop s) := by
  rintro ⟨x,hx,r⟩
  simp only [arc_after] at r
  exact n ⟨x,fun i hi => ((after_mem h).mp (hx i hi)).1,r⟩

theorem Nested.expand (n : Nested s) (M K) : Nested (CrossingDeletion.expand s M K) := by
  rintro ⟨⟨a,b,c,d⟩,hx,ab,bc,cd,ac,bd⟩
  simp only [Conflict.ends,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at hx
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨ea,ec,h1⟩ := expand_arc.mp ac
  obtain ⟨eb,ed,h2⟩ := expand_arc.mp bd
  have lt {i j} (h : i < j) (x : i = pack K (src K i) 0) (y : j = pack K (src K j) 0) :
      src K i < src K j := by
    apply lt_of_le_of_ne (Nat.div_le_div_right h.le)
    intro e
    exact h.ne (x.trans ((congrArg (fun u => pack K u 0) e).trans y.symm))
  refine n ⟨⟨_,_,_,_⟩,?_,lt ab (plain ha ea) (plain hb eb),
    lt bc (plain hb eb) (plain hc ec),lt cd (plain hc ec) (plain hd ed),h1,h2⟩
  simpa [Conflict.ends,src] using
    And.intro (expand_mem.mp ha).1 ⟨(expand_mem.mp hb).1,(expand_mem.mp hc).1,(expand_mem.mp hd).1⟩

end CrossingDeletion
