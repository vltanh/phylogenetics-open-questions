module
public import PendantKernel.ClassMap
@[expose] public section
noncomputable section
namespace PendantKernel

/-- Subsets selecting exactly one taxon over each projected label. -/
def transversals (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat) : Finset (Finset Nat) :=
  V.powerset.filter (fun q => q.image f = S ∧ Set.InjOn f q)

theorem mem_transversals (V : Finset Nat) (f : Nat → Nat) (S q : Finset Nat) :
    q ∈ transversals V f S ↔ q ⊆ V ∧ q.image f = S ∧ Set.InjOn f q := by
  classical
  simp only [transversals, Finset.mem_filter,Finset.mem_powerset]

theorem transversal_insert (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat)
    (r : Nat) (hr : r ∉ S) (x : Nat) (hx : x ∈ V) (fx : f x = r)
    (q : Finset Nat) (hq : q ∈ transversals V f S) :
    insert x q ∈ transversals V f (insert r S) := by
  obtain ⟨qsub,qim,qinj⟩ := (mem_transversals V f S q).mp hq
  have xq : x ∉ q := fun h => hr (qim ▸ fx ▸ Finset.mem_image_of_mem f h)
  apply (mem_transversals V f (insert r S) (insert x q)).mpr
  refine ⟨by simp only [Finset.insert_subset_iff]; exact ⟨hx,qsub⟩, ?_, ?_⟩
  · rw [Finset.image_insert,fx,qim]
  · apply Finset.injOn_of_card_image_eq
    rw [Finset.image_insert,fx,qim,Finset.card_insert_of_notMem hr,
      Finset.card_insert_of_notMem xq]
    have hc := Finset.card_image_of_injOn qinj
    rw [qim] at hc
    omega

theorem transversal_erase (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat)
    (r : Nat) (hr : r ∉ S) (q : Finset Nat) (hq : q ∈ transversals V f (insert r S))
    (x : Nat) (hx : x ∈ q) (fx : f x = r) : q.erase x ∈ transversals V f S := by
  obtain ⟨qsub,qim,qinj⟩ := (mem_transversals V f (insert r S) q).mp hq
  apply (mem_transversals V f S (q.erase x)).mpr
  refine ⟨(Finset.erase_subset x q).trans qsub, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have ha' := Finset.mem_erase.mp ha
      have hf : f a ∈ insert r S := qim ▸ Finset.mem_image_of_mem f ha'.2
      rcases Finset.mem_insert.mp hf with heq | heq
      · have ax : a = x := qinj ha'.2 hx (heq.trans fx.symm)
        exact (ha'.1 ax).elim
      · exact heq
    · intro hy
      have hf : y ∈ q.image f := qim.symm ▸ Finset.mem_insert_of_mem hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
      apply Finset.mem_image_of_mem
      apply Finset.mem_erase.mpr
      refine ⟨?_,ha⟩
      intro heq
      subst a
      exact hr (fx ▸ hy)
  · intro a ha b hb hab
    exact qinj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab

theorem transversals_card_step (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat)
    (r : Nat) (hr : r ∉ S) :
    (transversals V f (insert r S)).card = (V.filter (fun x => f x = r)).card *
      (transversals V f S).card := by
  classical
  let A := V.filter (fun x => f x = r)
  let B := transversals V f S
  have bij : (A ×ˢ B).card = (transversals V f (insert r S)).card := by
    apply Finset.card_bij (fun p _ => insert p.1 p.2)
    · intro p hp
      obtain ⟨hx,hq⟩ := Finset.mem_product.mp hp
      obtain ⟨hx,fx⟩ := Finset.mem_filter.mp hx
      exact transversal_insert V f S r hr p.1 hx fx p.2 hq
    · intro p hp u hu heq
      obtain ⟨hpA,hpB⟩ := Finset.mem_product.mp hp
      obtain ⟨huA,huB⟩ := Finset.mem_product.mp hu
      obtain ⟨pV,fp⟩ := Finset.mem_filter.mp hpA
      obtain ⟨uV,fu⟩ := Finset.mem_filter.mp huA
      obtain ⟨psub,pim,pinj⟩ := (mem_transversals V f S p.2).mp hpB
      obtain ⟨usub,uim,uinj⟩ := (mem_transversals V f S u.2).mp huB
      have pfresh : p.1 ∉ p.2 := fun h => hr (pim ▸ fp ▸ Finset.mem_image_of_mem f h)
      have ufresh : u.1 ∉ u.2 := fun h => hr (uim ▸ fu ▸ Finset.mem_image_of_mem f h)
      have pu : p.1 = u.1 := by
        have hm : p.1 ∈ insert u.1 u.2 := heq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with h | h
        · exact h
        · exact (hr (uim ▸ fp ▸ Finset.mem_image_of_mem f h)).elim
      have rest : p.2 = u.2 := by
        have er := congrArg (fun q : Finset Nat => q.erase p.1) heq
        simpa only [← pu,Finset.erase_insert pfresh,Finset.erase_insert (pu.symm ▸ ufresh)] using er
      exact Prod.ext pu rest
    · intro q hq
      obtain ⟨qsub,qim,qinj⟩ := (mem_transversals V f (insert r S) q).mp hq
      have hm : r ∈ q.image f := qim.symm ▸ Finset.mem_insert_self _ _
      obtain ⟨x,hx,fx⟩ := Finset.mem_image.mp hm
      refine ⟨(x,q.erase x),?_,?_⟩
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_filter.mpr ⟨qsub hx,fx⟩,transversal_erase V f S r hr q hq x hx fx⟩
      · exact Finset.insert_erase hx
  rw [Finset.card_product] at bij
  exact bij.symm

theorem transversals_card (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat) :
    (transversals V f S).card = ∏ r ∈ S, (V.filter (fun x => f x = r)).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : transversals V f ∅ = {∅} := by
      ext q
      simp only [transversals,Finset.mem_filter,Finset.mem_powerset,
        Finset.image_eq_empty,Finset.mem_singleton]
      constructor
      · intro h; exact h.2.1
      · intro h; subst q; simp [Set.InjOn]
    rw [heq]
    simp
  | @insert r S hr ih => rw [transversals_card_step V f S r hr,Finset.prod_insert hr,ih]

end PendantKernel
