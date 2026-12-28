module

public import ExplicitCover.Defs
public import ExplicitCover.PairRows

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

lemma survive_iff (T : Tree) (A : Finset ℕ) (a : T.leaves ∩ A ≠ ∅) (o : Orientation) :
    Extends o (T.profile A true) ↔
      Extends o (T.profile A false) ∧ lastLeaf T o ∈ A := by
  induction T generalizing o with
  | tip x =>
    have h : x ∈ A := by simpa [Finset.ext_iff] using a
    exact iff_of_true (by simp [Extends,profile,profileFrom])
      ⟨by simp [Extends,profile,profileFrom],h⟩
  | fork U V l r =>
    rw [fork_leaves,union_inter_distrib_right,ne_eq,union_eq_empty] at a
    rw [(canonical_rule U V o).2]
    by_cases u : U.leaves ∩ A = ∅
    · have v := fun h => a ⟨u,h⟩
      have n : lastLeaf U (shift [false] o) ∉ A := fun e => occupied _ e (last_in ..) u
      rw [extends_right u,extends_right u,r v]
      cases o [] <;> simp [win,n]
    by_cases v : V.leaves ∩ A = ∅
    · have n : lastLeaf V (shift [true] o) ∉ A := fun e => occupied _ e (last_in ..) v
      rw [extends_left u v,extends_left u v,l u]
      cases o [] <;> simp [win,n]
    rw [extends_both u v,extends_both u v,l u,r v]
    cases o [] <;> simp only [win] <;> tauto

lemma mixed_iff (h : T.labels.Nodup) (d : ∀ A ∈ F, Target T A) (k : ℕ)
    (m : Finset ℕ → Bool) :
    Requests T F id m k ↔ ∃ R : Rows k, Filtered T F m (out T R) R := by
  rw [Proof.mixed_requests _ h _ id m d]
  refine (color_iff_orient (F := F) (k := k) (req := fun A => T.profile A (m A))).trans ?_
  have eq (A) (a : A ∈ F) (o : Orientation) :
      Extends o (T.profile A (m A)) ↔
        Extends o (T.profile A false) ∧ (m A = true → lastLeaf T o ∈ A) := by
    cases m A
    · simp
    simp only [forall_const]
    exact survive_iff T A (d A a).active o
  constructor
  · rintro ⟨r,u⟩
    refine ⟨fun i => r i.val,fun A a _ => ?_⟩
    obtain ⟨i,p,w⟩ := u A a
    exact ⟨⟨i,p⟩,(eq A a _).mp w⟩
  rintro ⟨R,w⟩
  refine ⟨fun i => if p : i < k then R ⟨i,p⟩ else fun _ => false,fun A a => ?_⟩
  obtain ⟨i,z⟩ := w A a (d A a).2
  exact ⟨i.val,i.isLt,by simpa [i.isLt] using (eq A a (R i)).mpr z⟩

end
end Pairs

end ExplicitCover
