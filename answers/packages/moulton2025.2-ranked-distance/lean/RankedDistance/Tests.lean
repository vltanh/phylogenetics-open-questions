module
public import RankedDistance.Blocks
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

abbrev Tests (n : ℕ) := Finset (Cluster n × Cluster n)

def solid (E : Tests n) := ∀ e ∈ E, e.1.Nonempty ∧ e.2.Nonempty

def passes (e : Cluster n × Cluster n) (U : Cluster n) : Prop := e.1 ⊆ U ↔ e.2 ⊆ U

def meets (E : Tests n) (U : Cluster n) := ∀ e ∈ E, passes e U

variable {E : Tests n} {e : Cluster n × Cluster n}

theorem bad_pair (h : packed C) (p : A ∈ C) (q : B ∈ C) (ne : A ≠ B)
    (t : e.1.Nonempty ∧ e.2.Nonempty) (i : ¬passes e A) (j : ¬passes e B)
    (v : uniform (merge C A B) H) : passes e H := by
  have dis := disjoint_left.mp (h.1 _ p _ q ne)
  obtain ⟨x,l⟩ := t.1
  obtain ⟨y,r⟩ := t.2
  have k : e.1 ⊆ A → e.1 ⊆ B → False := fun a b => dis (a l) (b l)
  have g : e.2 ⊆ A → e.2 ⊆ B → False := fun a b => dis (a r) (b r)
  unfold passes at i j
  have m : e.1 ⊆ A ∪ B := by
    have o : e.1 ⊆ A ∨ e.1 ⊆ B := by tauto
    exact o.elim (fun s => s.trans subset_union_left) (fun s => s.trans subset_union_right)
  have n : e.2 ⊆ A ∪ B := by
    have o : e.2 ⊆ A ∨ e.2 ⊆ B := by tauto
    exact o.elim (fun s => s.trans subset_union_left) (fun s => s.trans subset_union_right)
  have f : A ∪ B ∈ merge C A B := mem_insert_self _ _
  exact ⟨fun z => n.trans (v.sub f (m l) (z l)),fun z => m.trans (v.sub f (n r) (z r))⟩

theorem test_bound (E : Tests n) (t : solid E) (C : Cover n) (h : packed C) :
    ∃ D : Cover n, packed D ∧ C.card ≤ D.card + E.card ∧
      ∀ U ∈ D, uniform C U ∧ meets E U := by
  induction E using Finset.strongInductionOn generalizing C with
  | _ E ih =>
    by_cases k : ∃ e ∈ E, ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ ¬passes e A ∧ ¬passes e B
    · obtain ⟨e,i,A,p,B,q,ne,f,g⟩ := k
      obtain ⟨x,u⟩ := h.2 _ p
      obtain ⟨y,v⟩ := h.2 _ q
      obtain ⟨D,d,r,w⟩ := ih (E.erase e) (erase_ssubset i)
        (fun a l => t _ (mem_erase.mp l).2) _ (h.merge p q)
      refine ⟨D,d,?_,?_⟩
      · have l := merge_card h p q ne
        have o := card_erase_add_one i
        omega
      intro U j
      obtain ⟨z,b⟩ := w U j
      refine ⟨((uniform_merge p q u v).mp z).1,?_⟩
      intro a l
      by_cases y : a = e
      · subst a
        exact bad_pair h p q ne (t e i) f g z
      exact b _ (mem_erase.mpr ⟨y,l⟩)
    let F := fun e => C.filter (fun U => ¬passes e U)
    have m : (C.filter (fun U => ¬meets E U)) ⊆ E.biUnion F := by
      intro U u
      obtain ⟨x,y⟩ := mem_filter.mp u
      unfold meets at y
      push Not at y
      obtain ⟨e,i,j⟩ := y
      exact mem_biUnion.mpr ⟨e,i,mem_filter.mpr ⟨x,j⟩⟩
    have b : (E.biUnion F).card ≤ E.card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ ∈ E, 1 := by
          apply sum_le_sum
          intro e i
          apply card_le_one.mpr
          intro A p B q
          obtain ⟨a,l⟩ := mem_filter.mp p
          obtain ⟨b,r⟩ := mem_filter.mp q
          by_contra ne
          exact k ⟨e,i,A,a,B,b,ne,l,r⟩
        _ = _ := by simp
    have sub := filter_subset (meets E) C
    refine ⟨C.filter (meets E),⟨fun _ a _ b => h.1 _ (sub a) _ (sub b),
      fun _ a => h.2 _ (sub a)⟩,?_,fun _ a => ⟨h.1.uniform (sub a),(mem_filter.mp a).2⟩⟩
    have d := card_filter_add_card_filter_not (s := C) (meets E)
    have l := (card_le_card m).trans b
    omega

end RankedDistance
