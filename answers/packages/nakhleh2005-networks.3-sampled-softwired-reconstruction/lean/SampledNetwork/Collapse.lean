module

public import SampledNetwork.Recognition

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


lemma incoming (F : Frontier N S) (hi : i ∈ S) (a : N.arc p (F.tip i)) :
    N.indegree (F.tip i) = 1 :=
  (F.simple hi).resolve_left (fun e => F.net.core.no_parent _ (e ▸ a))

lemma Two.up (C : F.Two i j p) : F.internal p := F.under C.pi (F.here C.iS)

lemma Bent.up (C : F.Bent i j p q h) : F.internal p := F.under C.pj (F.here C.jS)

lemma Bent.center (C : F.Bent i j p q h) : F.internal h :=
  F.under C.hi (F.here C.iS)

lemma Bent.parents (C : F.Bent i j p q h) (a : N.arc u h) : u = p ∨ u = q := by
  obtain ⟨x,y,_,e⟩ := Network.parents C.r
  have := (e _).mp a
  have := (e _).mp C.ph
  have := (e _).mp C.qh
  have := C.pq
  grind

lemma Bent.child (C : F.Bent i j p q h) (a : N.arc h u) : u = F.tip i :=
  one_ch (F.net.core.retic_out C.r) a C.hi

variable [DecidableEq X] [DecidableEq V]

def trim (F : Frontier N S) (i : X) (L : Finset V) (t : X → V)
    (endpoints : ∀ j ∈ S, j ≠ i → t j ∈ F.U ∧ t j ∉ L ∧
      N.Line (t j) (F.tip j) ∧ (t j = N.root ∨ N.indegree (t j) = 1))
    (distinct : ∀ j ∈ S, j ≠ i → ∀ k ∈ S, k ≠ i → t j = t k → j = k)
    (dead : ∀ u ∈ L, ∀ v ∈ F.U, N.arc u v → v ∈ L)
    (terminal : ∀ j ∈ S, j ≠ i → ∀ v ∈ F.U, N.arc (t j) v → v ∈ L)
    (rest : ∀ u ∈ F.U, u ∉ L → (∀ j ∈ S, j ≠ i → t j ≠ u) →
      (∀ j ∈ S, F.tip j ≠ u) ∧ ∀ v, N.arc u v → v ∉ L) : Frontier N (S.erase i) where
  net := F.net
  time := F.time
  sync := F.sync
  U := F.U \ L
  tip := t
  closed := by
    intro u v a hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨F.closed a h,fun m => n (dead u m v h a)⟩
  here := by
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    have e := endpoints j m ne
    exact mem_sdiff.mpr ⟨e.1,e.2.1⟩
  forced := by
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact (endpoints j m ne).2.2.1.trans (F.forced m)
  simple := by
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact (endpoints j m ne).2.2.2
  inj := by
    intro j k hj hk
    obtain ⟨n,m⟩ := mem_erase.mp hj
    obtain ⟨r,u⟩ := mem_erase.mp hk
    exact distinct j m n k u r
  terminal := by
    intro j v hj hv a
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    exact n (terminal j m ne v h a)
  full := by
    intro u hu n
    obtain ⟨a,b⟩ := mem_sdiff.mp hu
    obtain ⟨c,d⟩ := rest _ a b (fun _ m e => n _ (mem_erase.mpr ⟨e,m⟩))
    have e := F.full a c
    exact ⟨e.1,fun v ar => mem_sdiff.mpr ⟨e.2 v ar,d _ ar⟩⟩

def Two.contract (C : F.Two i j p) : Frontier N (S.erase i) := by
  apply F.trim i {F.tip i,F.tip j} (fun l => if l = j then p else F.tip l)
  · intro l hl li
    split
    · next e =>
      subst l
      have notin : p ∉ ({F.tip i,F.tip j} : Finset V) := by
        simp [(C.up.2 _ C.iS).symm,(C.up.2 _ C.jS).symm]
      have two := (other F.net C.pi C.pj (fun e => C.ij (F.inj C.iS C.jS e))).1
      refine ⟨C.up.1,notin,.single ⟨C.pj,F.incoming C.jS C.pj⟩,?_⟩
      by_cases e : p = N.root
      · exact .inl e
      exact .inr ((F.net.core.degrees e (positive_out C.pi)).resolve_right
        (fun z => by have := z.2; omega)).1
    next lj =>
      have ni : F.tip l ≠ F.tip i := fun e => li (F.inj hl C.iS e)
      have nj : F.tip l ≠ F.tip j := fun e => lj (F.inj hl C.jS e)
      exact ⟨F.here hl,by simp [ni,nj],.refl,F.simple hl⟩
  · intro l hl _ k hk _
    have := C.up.2 _ hk
    have := C.up.2 _ hl
    have := F.inj hl hk
    split_ifs <;> grind
  · intro u hu v hv a
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact (F.terminal C.iS hv a).elim
    exact (F.terminal C.jS hv a).elim
  · intro l hl _ v hv a
    split at a
    · simp only [mem_insert, mem_singleton]
      exact C.which a
    exact (F.terminal hl hv a).elim
  intro u _ notin miss
  have up : p ≠ u := by simpa using miss _ C.jS C.ij.symm
  simp only [mem_insert,mem_singleton,not_or] at notin
  constructor
  · intro l hl
    by_cases li : l = i
    · exact li.symm ▸ Ne.symm notin.1
    by_cases lj : l = j
    · exact lj.symm ▸ Ne.symm notin.2
    simpa [lj] using miss _ hl li
  intro v a hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact up (F.pinned C.iS C.pi a)
  exact up (F.pinned C.jS C.pj a)

def Fan.contract (C : F.Fan i j k p q h) : Frontier N (S.erase i) := by
  apply F.trim i {F.tip i,F.tip j,F.tip k,h}
    (fun l => if l = j then p else if l = k then q else F.tip l)
  · intro l hl li
    split
    · next e =>
      subst l
      refine ⟨C.up.1,?_,.single ⟨C.pj,F.incoming C.jS C.pj⟩,(F.net.side C.r C.ph).2⟩
      simp [(C.up.2 _ C.iS).symm,(C.up.2 _ C.jS).symm,(C.up.2 _ C.kS).symm,F.net.core.arc_ne C.ph]
    split
    · next e =>
      subst l
      refine ⟨C.flip.up.1,?_,.single ⟨C.qk,F.incoming C.kS C.qk⟩,(F.net.side C.r C.qh).2⟩
      simp [(C.flip.up.2 _ C.iS).symm,(C.flip.up.2 _ C.jS).symm,
        (C.flip.up.2 _ C.kS).symm,F.net.core.arc_ne C.qh]
    next lj lk =>
      have ni : F.tip l ≠ F.tip i := fun e => li (F.inj hl C.iS e)
      have nj : F.tip l ≠ F.tip j := fun e => lj (F.inj hl C.jS e)
      have nk : F.tip l ≠ F.tip k := fun e => lk (F.inj hl C.kS e)
      exact ⟨F.here hl,by simp [ni,nj,nk,C.center.2 _ hl],.refl,F.simple hl⟩
  · intro u hu _ v hv _
    have := C.up.2 _ hv
    have := C.up.2 _ hu
    have := C.flip.up.2 _ hv
    have := C.flip.up.2 _ hu
    have := C.pq
    have := F.inj hu hv
    split_ifs <;> grind
  · intro u hu v hv a
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact (F.terminal C.iS hv a).elim
    · exact (F.terminal C.jS hv a).elim
    · exact (F.terminal C.kS hv a).elim
    simp [C.child a]
  · intro l hl _ v hv a
    simp only [mem_insert,mem_singleton]
    split at a
    · rcases C.which a with rfl|rfl <;> simp
    split at a
    · rcases C.flip.which a with rfl|rfl <;> simp
    exact (F.terminal hl hv a).elim
  intro u _ notin miss
  have up : p ≠ u := by simpa using miss _ C.jS C.ij.symm
  have uq : q ≠ u := by simpa [C.jk.symm] using miss _ C.kS C.ik.symm
  simp only [mem_insert,mem_singleton,not_or] at notin
  constructor
  · intro l hl
    by_cases li : l = i
    · exact li.symm ▸ Ne.symm notin.1
    by_cases lj : l = j
    · exact lj.symm ▸ Ne.symm notin.2.1
    by_cases lk : l = k
    · exact lk.symm ▸ Ne.symm notin.2.2.1
    simpa [lj,lk] using miss _ hl li
  intro v a hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact notin.2.2.2 (F.pinned C.iS a C.hi)
  · exact up (F.pinned C.jS C.pj a)
  · exact uq (F.pinned C.kS C.qk a)
  exact (C.parents a).elim (fun e => up e.symm) (fun e => uq e.symm)

end Frontier

end

end SampledNetwork
