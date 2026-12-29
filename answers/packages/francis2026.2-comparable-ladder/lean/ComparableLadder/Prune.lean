module

public import ComparableLadder.StepDefs
public import ComparableLadder.Survival

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {u v w t p q r x y z a b c d l : ℕ}

theorem make_pair (H : N.normal) (e : N.edge p a) (f : N.edge p b) (he : a ≠ b) :
    N.pair p a b := by
  obtain ⟨v,V⟩ := H.binary e (fun hr => he (H.single hr e f))
  have hb := (V.only _ f).resolve_left he.symm
  exact hb.symm ▸ V

theorem leaf_clear (H : N.normal) (ha : a ∈ N.X) : N.Clear a :=
  ⟨H.noLeafRetic _ ha,fun _ e => (H.terminal ha e).elim⟩

theorem outside (H : N.normal) (e : N.edge p a) : p ∉ N.X := fun h => H.terminal h e

namespace Twig
variable (T : N.Twig a b p) (H : N.normal)
include T H

theorem a_live : a ∉ plain p b := by
  rintro (h|h)
  · exact (parent_ne H T.fork.left) (Eq.symm h)
  exact T.fork.ne h

theorem peel (hp : N.root ≠ p) : N.Peel (plain p b) b := by
  have hnp := outside H T.fork.left
  have hb := below_root H T.fork.right
  have hn : ¬ N.retic p := fun hr => T.fork.ne (H.single hr T.fork.left T.fork.right)
  refine ⟨?_,?_,?_,?_⟩
  · rintro (he|he)
    · exact hp he
    exact hb he
  · intro x hx
    simp [plain,show x ≠ p by rintro rfl;exact hnp hx]
  · rintro x u hx e (h|h)
    · change u = p at h
      exact ⟨a,T.a_live H,h.symm ▸ T.fork.left⟩
    change u = b at h
    subst u
    exact (hx (Or.inl (parent_eq (H.noLeafRetic b T.right) e T.fork.right))).elim
  · rintro u y (h|h) hy e
    · change u = p at h
      subst u
      have hy' := (T.fork.only _ e).resolve_right (fun he => hy (.inr he))
      subst y
      refine ⟨hn,leaf_clear H T.left,?_,?_⟩
      · rintro x f (he|he)
        · exact parent_ne H f he
        exact H.terminal (show x ∈ N.X by rw [show x = b from he];exact T.right) f
      · exact fun z hz f => ((T.fork.only _ f).resolve_right fun he => hz (.inr he)).symm
    exact (H.terminal (show u ∈ N.X by rw [show u = b from h];exact T.right) e).elim

end Twig

namespace Fork
variable (F : N.Fork b r p q) (H : N.normal)
include F H

theorem drop_head (e : N.pair p d r) : d ∉ forkDrop p q r b := by
  rintro (h|h|h|h)
  · exact parent_ne H e.left (Eq.symm h)
  · exact H.incomparable F.left F.right F.ne ((show d = q from h) ▸ edge_path e.left)
  · exact e.ne h
  · have he := parent_eq (H.noLeafRetic _ F.leaf) ((show d = b from h) ▸ e.left) F.edge
    exact parent_ne H F.left he

theorem incoming (E : N.edge x p) : x ∉ forkDrop p q r b := by
  rintro (h|h|h|h)
  · exact parent_ne H E h
  · exact H.incomparable F.right F.left F.ne.symm ((show x = q from h) ▸ edge_path E)
  · exact no_back H F.left ((show x = r from h) ▸ edge_path E)
  exact H.terminal F.leaf ((show x = b from h) ▸ E : N.edge b p)

end Fork

private theorem drop_swap : forkDrop p q r b = forkDrop q p r b := by
  ext i
  simp [forkDrop,or_left_comm]

namespace Tip
variable (T : N.Tip a b p q r d) (H : N.normal)
include T H

theorem a_live : a ∉ forkDrop p q r b := T.ret.drop_head H T.one

theorem d_live : d ∉ forkDrop p q r b := by
  rw [drop_swap]
  exact T.ret.flip.drop_head H T.two

theorem a_ne_d : a ≠ d := by
  intro h
  exact T.ret.ne (parent_eq (H.noLeafRetic _ T.left) T.one.left (h.symm ▸ T.two.left))

theorem peel : N.Peel (forkDrop p q r b) b := by
  let F := T.ret
  have hp := H.no_root F.left F.isRetic
  have hq := H.no_root F.right F.isRetic
  have hr := below_root H F.left
  have hb := below_root H F.edge
  refine ⟨?_,?_,?_,?_⟩
  · simp [forkDrop,hp,hq,hr,hb]
  · intro x hx
    have n (y z : ℕ) (e : N.edge y z) : x ≠ y := fun he => outside H e (he ▸ hx)
    simp [forkDrop,n _ _ F.left,n _ _ F.right,n _ _ F.edge]
  · intro x u hx e hd
    simp only [forkDrop,Set.mem_insert_iff, Set.mem_singleton_iff] at hd hx
    rcases hd with rfl|rfl|rfl|rfl
    · exact ⟨a,T.a_live H,T.one.left⟩
    · exact ⟨d,T.d_live H,T.two.left⟩
    · exact (hx ((H.parents F.left F.right F.ne x e).imp id Or.inl)).elim
    exact (hx (.inr (.inr (.inl (parent_eq (H.noLeafRetic _ F.leaf) e F.edge))))).elim
  intro u y hd hy e
  simp only [forkDrop,Set.mem_insert_iff,Set.mem_singleton_iff] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · have eq := (T.one.only _ e).resolve_right fun he => hy (.inr (.inr (.inl he)))
    subst y
    refine ⟨not_parent H F.isRetic F.left,leaf_clear H T.left,fun _ => F.incoming H,?_⟩
    exact fun z hz g => ((T.one.only z g).resolve_right fun he => hz (.inr (.inr (.inl he)))).symm
  · have eq := (T.two.only _ e).resolve_right fun he => hy (.inr (.inr (.inl he)))
    subst y
    refine ⟨not_parent H F.isRetic F.right,clean_head _ H _ _ _ _ _ F.flip T.two,?_,?_⟩
    · intro x ex
      rw [drop_swap]
      exact F.flip.incoming H ex
    exact fun z hz g => ((T.two.only z g).resolve_right fun he => hz (.inr (.inr (.inl he)))).symm
  · exact (hy (.inr (.inr (.inr (H.single F.isRetic e F.edge))))).elim
  exact (H.terminal F.leaf e).elim

end Tip
end Net
end ComparableLadder
