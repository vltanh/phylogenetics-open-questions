module
public import ArcChoices.Defs
@[expose] public noncomputable section
namespace ArcChoices
open scoped Classical
open Finset
variable {n m : ℕ} {A : Word n} {B : Word m} {p q : Cell n m}

theorem compatible.swap (h : compatible A B p q) : compatible A B q p := h.symm

theorem compatible.different (h : compatible A B p q) : p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rcases h with ⟨⟨h,k⟩,_⟩|⟨⟨h,k⟩,_⟩
  · exact ⟨h.ne,k.ne⟩
  exact ⟨h.ne',k.ne'⟩

theorem row_lt (h : p.1 < q.1) : index p < index q := by
  have hmul := Nat.mul_le_mul_right (m+1) (show p.1.val + 1 ≤ q.1.val from h)
  rw [Nat.add_mul, one_mul] at hmul
  unfold index
  omega

theorem index_inj : Function.Injective (@index n m) := by
  intro p q e
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · exact False.elim ((row_lt h).ne e)
  · unfold index at e
    rw [h] at e
    exact Prod.ext h (Fin.ext (Nat.add_left_cancel e))
  exact False.elim ((row_lt h).ne' e)

theorem viable_independent {n m : Nat} (A : Word n) (B : Word m) (L : Nat) :
    (∃ l, ArcAligned A B l ∧ L ≤ l.length) ↔
      ∃ I ⊆ viable A B L, Independent A B I ∧ L ≤ I.card := by
  constructor
  · rintro ⟨l,⟨ha,hb⟩,len⟩
    have hn : l.Nodup := ha.1.imp fun h e => h.1.ne (congrArg Prod.fst e)
    refine ⟨l.toFinset,?_,?_,by rwa [List.toFinset_card_of_nodup hn]⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, l,ha,len,List.mem_toFinset.mp hx⟩
    intro p hp q hq e
    simp only [List.mem_toFinset] at hp hq
    have h : ordered p q ∨ p = q ∨ ordered q p :=
      List.Pairwise.forall_of_forall_of_flip
        (R := fun x y => ordered x y ∨ x = y ∨ ordered y x)
        (fun _ _ => .inr (.inl rfl)) (ha.1.imp fun t => .inl t)
        (ha.1.imp fun t => .inr (.inr t)) hp hq
    rcases h with h|h|h
    · exact .inl ⟨h,hb _ hp _ hq h.1⟩
    · contradiction
    exact .inr ⟨h,hb _ hq _ hp h.1⟩
  rintro ⟨I,sub,hi,len⟩
  let r := fun (x y : Cell n m) => index x ≤ index y
  let _ : IsTrans _ r := ⟨fun _ _ _ => Nat.le_trans⟩
  let _ : Std.Antisymm r := ⟨fun _ _ h k => index_inj (Nat.le_antisymm h k)⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  refine ⟨I.sort r,⟨⟨?_,?_⟩,?_⟩,by simpa⟩
  · have h := I.pairwise_sort r
    have hn := I.sort_nodup r
    rw [List.pairwise_iff_getElem] at h ⊢
    intro i j hi' hj hij
    have ne : (I.sort r)[i] ≠ (I.sort r)[j] := hn.getElem_inj_iff.ne.mpr hij.ne
    rcases hi _ ((mem_sort r).mp (List.getElem_mem hi')) _
        ((mem_sort r).mp (List.getElem_mem hj)) ne with u|u
    · exact u.1
    exact False.elim ((row_lt u.1.1).not_ge (h i j hi' hj hij))
  · intro p hp
    obtain ⟨_,l,pl,_,hm⟩ := mem_filter.mp (sub ((mem_sort r).mp hp))
    exact pl.2 p hm
  intro p hp q hq lt
  rcases hi _ ((mem_sort r).mp hp) _ ((mem_sort r).mp hq)
      (fun e => lt.ne (congrArg Prod.fst e)) with t|t
  · exact t.2
  exact False.elim (lt.not_ge t.1.1.le)

end ArcChoices
