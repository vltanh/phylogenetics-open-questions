module

public import SampledNetwork.Links

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j k l d : X} {τ : V → ℕ}
open Network

namespace Frontier
variable {F : Frontier N S} {h r : V}

variable {G : Frontier M S} {D : Finset V} {E : Finset W}
  {m n z' p' q' h' : W} {R : V → W → Prop}


variable [DecidableEq V] [DecidableEq W] [DecidableEq X]

lemma Two.back (C : F.Two i j p) :
    insert (F.tip i) (insert (F.tip j) C.contract.U) = F.U := by
  change insert _ (insert _ (F.U \ {F.tip i,F.tip j})) = F.U
  ext u
  simp only [mem_insert,mem_singleton,mem_sdiff]
  have := F.here C.iS
  have := F.here C.jS
  grind

lemma Two.bounds (C : F.Two i j p) :
    C.contract.U ⊆ F.U ∧ F.tip j ∉ C.contract.U ∧ insert (F.tip j) C.contract.U ⊆ F.U ∧
      F.tip i ∉ insert (F.tip j) C.contract.U := by
  have ij : F.tip i ≠ F.tip j := fun e => C.ij (F.inj C.iS C.jS e)
  have sub : C.contract.U ⊆ F.U := sdiff_subset
  exact ⟨sub,by simp [Two.contract,trim],insert_subset (F.here C.jS) sub,
    by simp [Two.contract,trim,ij]⟩

lemma Two.restore (C : F.Two i j p) (B : G.Two i j p')
    (a : C.contract.Iso B.contract) : F.Iso G := by
  obtain ⟨R,link,tip⟩ := a
  have rp : R p p' := by
    simpa [Two.contract,trim] using tip _ (mem_erase.mpr ⟨C.ij.symm,C.jS⟩)
  obtain ⟨u,d,v,e⟩ := C.bounds
  obtain ⟨u',d',v',e'⟩ := B.bounds
  have first := link.add_tip F G C.jS C.pj B.pj rp u u' d d'
  have second := first.add_tip F G C.iS C.pi B.pi (.inl rp) v v' e e'
  rw [C.back,B.back] at second
  refine ⟨_,second,?_⟩
  intro l hl
  by_cases li : l = i
  · subst l
    exact .inr ⟨rfl,rfl⟩
  by_cases lj : l = j
  · subst l
    exact .inl (.inr ⟨rfl,rfl⟩)
  left; left
  simpa [Two.contract,trim,lj] using tip _ (mem_erase.mpr ⟨li,hl⟩)

lemma Fan.back (C : F.Fan i j k p q h) :
    insert (F.tip i) (insert (F.tip j) (insert (F.tip k) (insert h C.contract.U))) = F.U := by
  change insert _ (insert _ (insert _ (insert _ (F.U \ {F.tip i,F.tip j,F.tip k,h})))) = F.U
  ext u
  simp only [mem_insert,mem_singleton,mem_sdiff]
  have := F.here C.iS
  have := F.here C.jS
  have := F.here C.kS
  have := C.center.1
  grind

lemma Fan.bounds (C : F.Fan i j k p q h) :
    h ∉ C.contract.U ∧ F.tip i ∉ C.contract.U ∧
    insert h C.contract.U ⊆ F.U ∧ F.tip k ∉ insert h C.contract.U ∧
    insert (F.tip k) (insert h C.contract.U) ⊆ F.U ∧
      F.tip j ∉ insert (F.tip k) (insert h C.contract.U) ∧
    insert (F.tip j) (insert (F.tip k) (insert h C.contract.U)) ⊆ F.U ∧
      F.tip i ∉ insert (F.tip j) (insert (F.tip k) (insert h C.contract.U)) := by
  have ij : F.tip i ≠ F.tip j := fun e => C.ij (F.inj C.iS C.jS e)
  have ik : F.tip i ≠ F.tip k := fun e => C.ik (F.inj C.iS C.kS e)
  have jk : F.tip j ≠ F.tip k := fun e => C.jk (F.inj C.jS C.kS e)
  have u : C.contract.U ⊆ F.U := sdiff_subset
  have v := insert_subset C.center.1 u
  have w := insert_subset (F.here C.kS) v
  refine ⟨?_,?_,v,?_,w,?_,insert_subset (F.here C.jS) w,?_⟩ <;>
    simp [Fan.contract,trim,C.center.2 _ C.iS,C.center.2 _ C.jS,C.center.2 _ C.kS,ij,ik,jk]

lemma Fan.restore (C : F.Fan i j k p q h) (B : G.Fan i j k p' q' h')
    (a : C.contract.Iso B.contract) : F.Iso G := by
  obtain ⟨R,link,tip⟩ := a
  have rp : R p p' := by
    simpa [Fan.contract,trim] using tip _ (mem_erase.mpr ⟨C.ij.symm,C.jS⟩)
  have rq : R q q' := by
    simpa [Fan.contract,trim,C.jk.symm] using tip _ (mem_erase.mpr ⟨C.ik.symm,C.kS⟩)
  obtain ⟨x,y,u,d,v,e,w,f⟩ := C.bounds
  obtain ⟨x',y',u',d',v',e',w',f'⟩ := B.bounds
  have s0 := link.add_h C B rp rq x x' y y'
  have s1 := s0.add_tip F G C.kS C.qk B.qk (.inl rq) u u' d d'
  have s2 := s1.add_tip F G C.jS C.pj B.pj (.inl (.inl rp)) v v' e e'
  have s3 := s2.add_tip F G C.iS C.hi B.hi (.inl (.inl (.inr ⟨rfl,rfl⟩))) w w' f f'
  rw [C.back,B.back] at s3
  refine ⟨_,s3,?_⟩
  intro l hl
  by_cases li : l = i
  · subst l
    exact .inr ⟨rfl,rfl⟩
  by_cases lj : l = j
  · subst l
    exact .inl (.inr ⟨rfl,rfl⟩)
  by_cases lk : l = k
  · subst l
    exact .inl (.inl (.inr ⟨rfl,rfl⟩))
  left; left; left; left
  simpa [Fan.contract,trim,lj,lk] using tip _ (mem_erase.mpr ⟨li,hl⟩)

lemma reconstruct [Fintype X] (F : Frontier N S) (G : Frontier M S) (ne : S.Nonempty)
    (eq : N.support = M.support) : F.Iso G := by
  induction S using (measure Finset.card).wf.induction with
  | h S ih =>
    by_cases alive : ∃ u, F.internal u
    · rcases F.latest alive with ⟨i,j,p,C⟩|⟨i,j,k,p,q,h,C⟩
      · obtain ⟨p',B⟩ := same_two G eq C
        exact C.restore B (ih (S.erase i) (card_erase_lt_of_mem C.iS)
          C.contract B.contract ⟨j,mem_erase.mpr ⟨C.ij.symm,C.jS⟩⟩)
      obtain ⟨p',q',h',B⟩ := (C.signal.agrees G eq).recognize
      exact C.restore B (ih (S.erase i) (card_erase_lt_of_mem C.iS)
        C.contract B.contract ⟨j,mem_erase.mpr ⟨C.ij.symm,C.jS⟩⟩)
    obtain ⟨i,hi⟩ := ne
    apply Iso.trivial F G hi
    intro j hj
    by_contra ij
    obtain ⟨p,a⟩ := F.parent hj hi ij
    exact alive ⟨p,F.under a (F.here hj)⟩

end Frontier

namespace Proof

/-- Theorem `thm:temporal`. Simultaneous restrictions identify temporal tree-child networks. -/
theorem temporal_reconstruction {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X)
    (hN : N.binaryTreeChild) (hM : M.binaryTreeChild)
    (τ : V → ℕ) (σ : W → ℕ) (tN : N.temporal τ) (tM : M.temporal σ)
    (e : N.support = M.support) : N.isomorphic M := by
  obtain ⟨i,_⟩ := hN.witness N.root
  obtain ⟨_,link,tip⟩ := Frontier.reconstruct (Frontier.whole hN tN)
    (Frontier.whole hM tM) ⟨i,mem_univ _⟩ e
  exact link.full hN hM (fun j => tip _ (mem_univ j))

end Proof

end

end SampledNetwork
