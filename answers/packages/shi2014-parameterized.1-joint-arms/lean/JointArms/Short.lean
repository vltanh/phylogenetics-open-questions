module
public import JointArms.Cells
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem trim {S : Set (Set X)} {a b : X}
    (ab : Short S a b) (ba : Short S b a) (e : Set X) (he : e ∈ S) :
    ∃ f ∈ S, ∀ x, x ≠ a → (x ∈ e ↔ Equiv.swap a b x ∈ f) := by
  by_cases ha : a ∈ e <;> by_cases hb : b ∈ e
  · refine ⟨e,he,?_⟩
    intro x xa
    by_cases xb : x = b
    · subst x; simp [ha,hb]
    rw [Equiv.swap_apply_of_ne_of_ne xa xb]
  · rcases ab e he ha hb with ⟨rfl,k⟩|⟨rfl,k⟩|⟨k,_⟩
    · exact ⟨_,k,fun x _ => by simp [Equiv.swap_apply_def]; split_ifs <;> grind⟩
    · exact ⟨_,k,fun x _ => by simp [Equiv.swap_apply_def]; split_ifs <;> grind⟩
    refine ⟨_,k,?_⟩
    intro x xa
    by_cases xb : x = b
    · subst x; simp [hb]
    rw [Equiv.swap_apply_of_ne_of_ne xa xb]
    simp [xa]
  · rcases ba e he hb ha with ⟨rfl,k⟩|⟨rfl,k⟩|⟨_,k⟩
    · exact ⟨_,k,fun x _ => by simp [Equiv.swap_apply_def]; split_ifs <;> grind⟩
    · exact ⟨_,k,fun x _ => by simp [Equiv.swap_apply_def]; split_ifs <;> grind⟩
    refine ⟨_,k,?_⟩
    intro x xa
    by_cases xb : x = b
    · subst x; simp [hb]
    rw [Equiv.swap_apply_of_ne_of_ne xa xb]
    simp [xa]
  refine ⟨e,he,?_⟩
  intro x xa
  by_cases xb : x = b
  · subst x; simp [ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne xa xb]

private lemma moveCut {S : Set (Set X)} {a b x y z w : X}
    (ab : Short S a b) (ba : Short S b a)
    (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) (hw : w ≠ a) :
    witnesses S x y z w → witnesses S (Equiv.swap a b x) (Equiv.swap a b y)
      (Equiv.swap a b z) (Equiv.swap a b w) := by
  rintro ⟨e,he,u,v,t,s⟩
  obtain ⟨f,hf,g⟩ := trim ab ba e he
  exact ⟨f,hf,(g x hx).mp u,(g y hy).mp v,mt (g z hz).mpr t,mt (g w hw).mpr s⟩

theorem cutIff {S : Set (Set X)} {a b x y z w : X}
    (ab : Short S a b) (ba : Short S b a)
    (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) (hw : w ≠ a) :
    witnesses S x y z w ↔ witnesses S (Equiv.swap a b x) (Equiv.swap a b y)
      (Equiv.swap a b z) (Equiv.swap a b w) := by
  refine ⟨moveCut ab ba hx hy hz hw,?_⟩
  have ne (x : X) (h : x ≠ a) : Equiv.swap a b x ≠ b :=
    fun e => h ((Equiv.swap a b).injective (by simpa using e))
  intro k
  simpa [Equiv.swap_comm b a] using moveCut ba ab (ne x hx) (ne y hy) (ne z hz) (ne w hw) k

theorem shortPath {S : I → Set (Set X)} {a b : X} (oriented : Bool)
    (h : ∀ i, Short (S i) a b ∧ Short (S i) b a) :
    SameAfter (profile S oriented) a (Equiv.swap a b) := by
  constructor
  · intro x y z w u v s t i
    exact or_congr (cutIff (h i).1 (h i).2 u v s t) (cutIff (h i).1 (h i).2 s t u v)
  intro x y z u v s i
  exact and_congr Iff.rfl (cutIff (h i).1 (h i).2 u v s s)

end JointArms
