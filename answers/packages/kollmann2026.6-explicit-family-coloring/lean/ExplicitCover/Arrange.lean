module

public import ExplicitCover.PairLayout

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

lemma number_jobs {v w : Fin k → ℕ} (a : ∀ A ∈ C, ∃ i, A = {v i,w i}) :
    C.card ≤ k ∧ ∃ e : Job C k ≃ Fin k, ∀ A : ↥C, A.val = {v (e (.inl A)), w (e (.inl A))} := by
  choose f hf using (fun i : ↥C => a _ i.property)
  have inj : Function.Injective f := by
    intro i j he
    exact Subtype.ext ((hf i).trans (by rw [he,hf j]))
  have b : C.card ≤ k := by simpa using Fintype.card_le_of_injective f inj
  obtain ⟨e,he⟩ := extend_inj (γ := Fin (k-C.card)) f inj (by simp;omega)
  exact ⟨b,e,fun A => by rw [he,hf A]⟩

lemma choose_loss {g : Job C k → ℕ} {v w : Job C k → ℕ}
    (s : Split U V C) (h : Legal U V g)
    (l : ∀ j x, Must U g j x → v j = x) (r : ∀ j x, Must V g j x → w j = x) :
    (∀ A : ↥C, A.val = {v (.inl A),w (.inl A)}) ∧
    (∀ j, g j = v j ∨ g j = w j) := by
  constructor
  · intro A
    obtain ⟨x,hx,y,hy,he⟩ := s _ A.property
    have a := l (.inl A) x ⟨hx,show x ∈ A.val by rw [he];simp⟩
    have b := r (.inl A) y ⟨hy,show y ∈ A.val by rw [he];simp⟩
    exact he.trans (by rw [a,b])
  rintro (A|i)
  · have a := h.1 A
    obtain ⟨x,hx,y,hy,he⟩ := s _ A.property
    have m : forced g A ∈ U.leaves ∪ V.leaves := by
      have t := a
      rw [he,mem_insert,mem_singleton] at t
      rcases t with t|t <;> rw [t] <;> simp [hx,hy]
    rcases mem_union.mp m with u|u
    · exact .inl (l (.inl A) _ ⟨u,a⟩).symm
    exact .inr (r (.inl A) _ ⟨u,a⟩).symm
  have m := h.2 i
  rw [fork_leaves] at m
  rcases mem_union.mp m with u|u
  · exact .inl (l (.inr i) _ ⟨u,rfl⟩).symm
  exact .inr (r (.inr i) _ ⟨u,rfl⟩).symm

lemma arrange (h : (fork U V).labels.Nodup) (p : OnlyPairs F)
    {g : Job (crossing U V F) k → ℕ} (b : (crossing U V F).card ≤ k) (d : Legal U V g)
    {l r : Rows k} (hl : Good U F l) (hr : Good V F r)
    (al : Fits U g (out U l)) (ar : Fits V g (out V r)) :
    ∃ R : Rows k, Good (fork U V) F R ∧
      (∀ x ∈ U.leaves, bag (out (fork U V) R) x + bag g x = bag (out U l) x) ∧
      (∀ x ∈ V.leaves, bag (out (fork U V) R) x + bag g x = bag (out V r) x) := by
  let C := crossing U V F
  have diff := (nodup.mp h).2.2
  have s := cross_split diff p
  obtain ⟨u,a⟩ := al.get s diff b
  obtain ⟨v,z⟩ := ar.get s.rev diff.symm b
  obtain ⟨pair,loss⟩ := choose_loss (v := out U l ∘ u) (w := out V r ∘ v) s d a z
  let e : Job C k ≃ Fin k := Fintype.equivFinOfCardEq (job_size b)
  let left := e.symm.trans u
  let right := e.symm.trans v
  let R : Rows k := fun i =>
    branch (decide (g (e.symm i) = out U l (left i))) (l (left i)) (r (right i))
  have il : below R false = l ∘ left := rfl
  have ir : below R true = r ∘ right := rfl
  have m : Layout U V C R e g := by
    constructor
    · intro A
      simpa only [L,Rgt,il,ir,out,Function.comp_apply,left,right,Equiv.trans_apply,
        Equiv.symm_apply_apply] using pair A
    intro j
    have q : R (e j) [] = decide (g j = out U l (u j)) := by
      simp [R,branch,left]
    rw [lost,q]
    simp only [L,Rgt,il,ir,out,Function.comp_apply,left,right,Equiv.trans_apply,
      Equiv.symm_apply_apply,decide_eq_true_eq]
    exact (loss j).elim (fun w => by simp [w,out]) (fun w => by split <;> assumption)
  refine ⟨R,(cross_rows h p R).mpr ⟨il ▸ hl.reindex left,ir ▸ hr.reindex right,?_⟩,?_,?_⟩
  · exact fun A a => ⟨_,m.cross ⟨A,a⟩⟩
  · intro x hx
    rw [(m.bal diff).1 _ hx]
    exact bag_comp left (out U l) x
  intro x hx
  rw [(m.bal diff).2 _ hx]
  exact bag_comp right (out V r) x

end
end Pairs

end ExplicitCover
