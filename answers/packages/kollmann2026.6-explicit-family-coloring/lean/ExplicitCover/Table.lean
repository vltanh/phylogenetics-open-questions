module

public import ExplicitCover.Survivor

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

lemma table_iff (h : T.labels.Nodup) (p : OnlyPairs F) (m : Finset ℕ → Bool)
    (Z v : Fin k → ℕ) :
    table F m Z T v ↔ ∃ R : Rows k, Filtered T F m Z R ∧ out T R = v := by
  induction T generalizing v with
  | tip x =>
    constructor
    · intro a
      refine ⟨fun _ _ => false,?_,funext fun i => Eq.symm (a i)⟩
      intro A ha b
      have := card_le_card b
      rw [p _ ha,tip_leaves,card_singleton] at this
      omega
    rintro ⟨_,_,rfl⟩
    exact fun _ => rfl
  | fork U V l r =>
    obtain ⟨hl,hr,_⟩ := Tree.nodup.mp h
    constructor
    · rintro ⟨a,b,x,y,j,z⟩
      obtain ⟨u,i,rfl⟩ := (l hl _).mp x
      obtain ⟨w,q,rfl⟩ := (r hr _).mp y
      let R : Rows k := fun i => branch (decide (v i = out V w i)) (u i) (w i)
      refine ⟨R,(filtered_parts h p R m Z).mpr ⟨i,q,z⟩,?_⟩
      funext i
      change lastLeaf (fork U V) (R i) = _
      rw [(canonical_rule U V _).2]
      change win (out U u i) (out V w i) (decide (v i = out V w i)) = _
      simp only [win,decide_eq_true_eq]
      split
      · exact Eq.symm (by assumption)
      exact Eq.symm ((j i).resolve_right (by assumption))
    rintro ⟨R,mh,rfl⟩
    obtain ⟨u,w,z⟩ := (filtered_parts h p R m Z).mp mh
    refine ⟨_,_,(l hl _).mpr ⟨_,u,rfl⟩,(r hr _).mpr ⟨_,w,rfl⟩,fun i => ?_,z⟩
    unfold out
    rw [(canonical_rule U V _).2]
    cases R i [] <;> simp [win,below]

end
end Pairs

end ExplicitCover
