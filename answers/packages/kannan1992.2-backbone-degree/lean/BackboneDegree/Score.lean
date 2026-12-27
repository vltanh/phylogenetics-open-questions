module
public import BackboneDegree.Defs
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}


def taxa {α : Type} [DecidableEq α] (t : Shape α) := t.labels.toFinset

def states (c : Fin n → Fin r) (t : Shape (Fin n)) := (taxa t).image c

@[simp] theorem taxa_tip {α : Type} [DecidableEq α] (x : α) :
    taxa (.tip x) = {x} := by simp [taxa,labels]

@[simp] theorem taxa_fork {α : Type} [DecidableEq α] (l b : Shape α) :
    taxa (.fork l b) = taxa l ∪ taxa b := by simp [taxa,labels]

theorem taxa_ne {α : Type} [DecidableEq α] (t : Shape α) : (taxa t).Nonempty := by
  induction t with
  | tip a => simp
  | fork l b il _ => rw [taxa_fork]; exact il.mono subset_union_left

theorem state_ne (c : Fin n → Fin r) (t : Shape (Fin n)) : (states c t).Nonempty :=
  (taxa_ne t).image c

@[simp] theorem state_tip (x : Fin n) : states c (.tip x) = {c x} := by simp [states]

@[simp] theorem state_fork : states c (.fork l b) = states c l ∪ states c b := by
  simp [states,image_union]

def gap {α : Type} [DecidableEq α] (x y : α) := if x = y then 0 else 1

theorem gap_zero {α : Type} [DecidableEq α] {x y : α} : gap x y = 0 ↔ x = y := by
  simp [gap]

theorem attach_score {A : Finset (Fin r)} {x : Fin r} {p : ℕ}
    (h : (insert x A).card ≤ p + 1) (z : Fin r) :
    (insert z A).card ≤ gap z x + p + 1 ∧
    ((insert z A).card = gap z x + p + 1 →
      (insert x A).card = p+1 ∧ (z ∈ A → x = z)) := by
  by_cases hz : z = x
  · subst z
    simp [gap,h]
  have le : A.card ≤ (insert x A).card := card_le_card (subset_insert _ _)
  have le' := card_insert_le z A
  simp only [gap,ite_eq_right hz]
  refine ⟨by omega,fun eq => ⟨by omega,fun he => ?_⟩⟩
  rw [insert_eq_of_mem he] at eq
  omega

theorem insert_bound (z : Fin r) (A B : Finset (Fin r)) :
    (insert z (A ∪ B)).card + 1 ≤ (insert z A).card + (insert z B).card ∧
    ((insert z (A ∪ B)).card + 1 = (insert z A).card + (insert z B).card ↔
      A ∩ B ⊆ {z}) := by
  have he := card_union_add_card_inter (insert z A) (insert z B)
  rw [show insert z A ∪ insert z B = insert z (A ∪ B) by ext; simp,
      show insert z A ∩ insert z B = insert z (A ∩ B) by ext; simp; grind] at he
  have hp := card_pos.mpr (show (insert z (A ∩ B)).Nonempty from ⟨z,mem_insert_self _ _⟩)
  refine ⟨by omega,⟨fun eq => ?_,fun hs => ?_⟩⟩
  · intro x hx
    exact mem_singleton.mpr ((card_le_one (s := insert z (A ∩ B))).mp (by omega)
      x (mem_insert_of_mem hx) z (mem_insert_self _ _))
  · have hh : insert z (A ∩ B) = {z} :=
      Subset.antisymm (insert_subset (mem_singleton_self _) hs)
        (singleton_subset_iff.mpr (mem_insert_self _ _))
    rwa [hh,card_singleton] at he

def critical (c : Fin n → Fin r) : Shape (Fin n) → Finset (Fin r) → Prop
  | .tip _, _ => True
  | .fork l b, O =>
      ((states c l ∪ states c b) ∩ O).card ≤ 1 ∧
      critical c l (states c b ∪ O) ∧ critical c b (states c l ∪ O)

theorem score_lower (hf : agrees c t f) :
    (insert (f []) (states c t)).card ≤ changes t f + 1 ∧
    ((insert (f []) (states c t)).card = changes t f + 1 → ∀ O,
      states c t ∩ O ⊆ {f []} → critical c t O) := by
  induction t generalizing f with
  | tip a =>
    simp only [agrees] at hf
    simp [changes,hf,critical]
  | fork l b il ib =>
    rw [agrees] at hf
    obtain ⟨hl,fl⟩ := il hf.1
    obtain ⟨hb,fb⟩ := ib hf.2
    obtain ⟨al,el⟩ := attach_score hl (f [])
    obtain ⟨ab,eb⟩ := attach_score hb (f [])
    obtain ⟨h,e⟩ := insert_bound (f []) (states c l) (states c b)
    simp only [state_fork,changes]
    unfold gap at *
    refine ⟨by omega,fun eq O ho => ?_⟩
    obtain ⟨sl,zl⟩ := el (by omega)
    obtain ⟨sb,zb⟩ := eb (by omega)
    have ee := e.mp (by omega)
    rw [critical]
    refine ⟨(card_le_card ho).trans (by simp),fl sl _ ?_,fb sb _ ?_⟩
    · intro x hx
      obtain ⟨hl',h'⟩ := mem_inter.mp hx
      have m : x = f [] := mem_singleton.mp (by
        rcases mem_union.mp h' with hr|hr
        · exact ee (mem_inter.mpr ⟨hl',hr⟩)
        exact ho (mem_inter.mpr ⟨mem_union_left _ hl',hr⟩))
      subst x
      exact mem_singleton.mpr (zl hl').symm
    · intro x hx
      obtain ⟨hb',h'⟩ := mem_inter.mp hx
      have m : x = f [] := mem_singleton.mp (by
        rcases mem_union.mp h' with hr|hr
        · exact ee (mem_inter.mpr ⟨hr,hb'⟩)
        exact ho (mem_inter.mpr ⟨mem_union_right _ hb',hr⟩))
      subst x
      exact mem_singleton.mpr (zb hb').symm

end BackboneDegree
