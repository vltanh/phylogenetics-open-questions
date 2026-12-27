module

public import SampledNetwork.Signals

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


lemma recognize_two (F : Frontier N S) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (test : ∀ s, N.legalSwitch s → F.Pair s i j) : ∃ p, F.Two i j p := by
  cases F.classify hi hj ij (fun s hs => ⟨j,hj,ij,test s hs⟩) with
  | @cherry k p C =>
    obtain ⟨s,hs⟩ := N.choose_switch
    obtain rfl := (test s hs).unique (C.pair s) hj C.jS ij C.ij
    exact ⟨p,C⟩
  | @center l k p q h C =>
    obtain ⟨s,hs,a⟩ := C.first
    obtain ⟨t,ht,b⟩ := C.flip.first
    exact (C.jk (((test _ hs).unique a hj C.jS ij C.ij).symm.trans
      ((test _ ht).unique b hj C.kS ij C.ik))).elim
  | @side k p q h C =>
    obtain ⟨s,hs,a⟩ := C.first
    obtain rfl := (test _ hs).unique a.swap hj C.iS ij C.ij.symm
    exact (C.other (Function.update_self ..) (test _ (update_legal hs C.qh))).elim

lemma Signal.recognize (a : F.Signal i j k) : ∃ p q h, F.Fan i j k p q h := by
  have partners : F.HasPartner i := by
    intro s hs
    rcases a.split _ hs with b|b
    · exact ⟨j,a.jS,a.ij,b⟩
    exact ⟨k,a.kS,a.ik,b⟩
  cases F.classify a.iS a.jS a.ij partners with
  | @cherry l p C =>
    obtain ⟨s,hs,b⟩ := a.left
    obtain ⟨t,ht,c⟩ := a.right
    exact (a.jk ((b.unique (C.pair s) a.jS C.jS a.ij C.ij).trans
      (c.unique (C.pair t) a.kS C.jS a.ik C.ij).symm)).elim
  | @center b c p q h C =>
    obtain ⟨s,hs,u⟩ := C.first
    obtain ⟨t,ht,v⟩ := C.flip.first
    have ub := a.choices hs C.jS C.ij u
    have vc := a.choices ht C.kS C.ik v
    rcases ub with rfl|rfl
    · obtain rfl := vc.resolve_left C.jk.symm
      exact ⟨_,_,_,C⟩
    obtain rfl := vc.resolve_right C.jk.symm
    exact ⟨_,_,_,C.flip⟩
  | @side l p q h C =>
    obtain ⟨s,hs,b⟩ := C.first
    rcases a.choices hs C.iS C.ij.symm b.swap with rfl|rfl
    · exact (a.not_side C).elim
    exact (a.flip.not_side C).elim

variable [DecidableEq X] {A : Finset X}

lemma triple_on (a : i ∈ A) (b : j ∈ A) (c : k ∈ A) :
    N.Trip s (N.leaf i) (N.leaf j) (N.leaf k) ↔
      ∃ C ∈ N.projectedClusters s A, i ∈ C ∧ j ∈ C ∧ k ∉ C := by
  constructor
  · rintro ⟨u,r,t,n⟩
    have x : i ∈ N.desc s A u := mem_desc.mpr ⟨a,r⟩
    have y : j ∈ N.desc s A u := mem_desc.mpr ⟨b,t⟩
    have z : k ∉ N.desc s A u := fun m => n (mem_desc.mp m).2
    exact ⟨_,project_iff.mpr ⟨⟨_,x⟩,fun eq => z (eq.symm ▸ c),u,rfl⟩,x,y,z⟩
  rintro ⟨C,hC,x,y,z⟩
  obtain ⟨_,_,u,rfl⟩ := project_iff.mp hC
  exact ⟨u,(mem_desc.mp x).2,(mem_desc.mp y).2,fun h => z (mem_desc.mpr ⟨c,h⟩)⟩

variable {G : Frontier M S} {r' : W → W}

lemma restrict_triple (F : Frontier N S) (G : Frontier M S)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k)
    (a : i ∈ A) (b : j ∈ A) (c : k ∈ A)
    (e : N.projectedClusters s A = M.projectedClusters r' A) :
    F.T s i j k ↔ G.T r' i j k := by
  rw [F.original hi hj hk ij ik,G.original hi hj hk ij ik,triple_on a b c,triple_on a b c,e]

variable [Fintype X] [DecidableEq V] [DecidableEq W]

lemma match_on (eq : N.support = M.support)
    (lo : 3 ≤ A.card) (up : A.card ≤ 4) (hs : N.legalSwitch s) :
    ∃ t, M.legalSwitch t ∧ N.projectedClusters s A = M.projectedClusters t A := by
  have m : (A,N.projectedClusters s A) ∈ M.support := by
    rw [← eq]
    exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,
      mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,lo,up⟩,rfl⟩⟩
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp m
  obtain ⟨B,hB,e⟩ := mem_image.mp ht'
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  exact ⟨t,(mem_filter.mp ht).2,eq.symm⟩

lemma match_three (F : Frontier N S) (G : Frontier M S) (eq : N.support = M.support)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hs : N.legalSwitch s) : ∃ t, M.legalSwitch t ∧ (F.T s i j k ↔ G.T t i j k) := by
  have lo : 3 ≤ ({i,j,k} : Finset X).card := by simp [ij,ik,jk]
  obtain ⟨t,ht,e⟩ := match_on eq lo (card_le_three.trans (by decide)) hs
  exact ⟨t,ht,F.restrict_triple G hi hj hk ij ik (by simp) (by simp) (by simp) e⟩

lemma seen (F : Frontier N S) (G : Frontier M S) (eq : N.support = M.support)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : F.Seen i j k) : G.Seen i j k := by
  obtain ⟨s,hs,h⟩ := a
  obtain ⟨t,ht,e⟩ := F.match_three G eq hi hj hk ij ik jk hs
  exact ⟨t,ht,e.mp h⟩

lemma same_two (G : Frontier M S) (eq : N.support = M.support)
    (C : F.Two i j p) : ∃ v, G.Two i j v := by
  apply G.recognize_two C.iS C.jS C.ij
  intro t ht k hk ik jk
  obtain ⟨s,_,e⟩ := G.match_three F eq.symm C.iS C.jS hk C.ij ik jk ht
  exact e.mpr (C.pair s k hk ik jk)

lemma Signal.paired (a : F.Signal i j k) (G : Frontier M S) (eq : N.support = M.support)
    (hs : M.legalSwitch r') (choose : G.T r' i j k) : G.Pair r' i j := by
  intro l hl il jl
  have lo : 3 ≤ ({l,i,j,k} : Finset X).card := by
    refine le_trans (b := ({i,j,k} : Finset X).card) ?_ (card_le_card (subset_insert _ _))
    simp [a.ij,a.ik,a.jk]
  obtain ⟨s,ht,e⟩ := match_on eq.symm lo card_le_four hs
  have dir := (G.restrict_triple F a.iS a.jS a.kS a.ij a.ik
    (by simp) (by simp) (by simp) e).mp choose
  have pair := (a.split _ ht).resolve_right
    (fun bad => Trip.exclude dir F.net (bad j a.jS a.ij a.jk.symm))
  exact (G.restrict_triple F a.iS a.jS hl a.ij il
    (by simp) (by simp) (by simp) e).mpr (pair l hl il jl)

lemma Signal.transported (a : F.Signal i j k) (G : Frontier M S)
    (eq : N.support = M.support) : G.Transfer i j k := by
  intro l hl il jl kl obs
  exact F.seen G eq a.iS hl a.kS il a.ik kl.symm
    (a.from_j l hl il jl kl (G.seen F eq.symm a.jS hl a.kS jl a.jk kl.symm obs))

lemma Signal.attain (a : F.Signal i j k) (G : Frontier M S)
    (eq : N.support = M.support) : ∃ t, M.legalSwitch t ∧ G.Pair t i j := by
  obtain ⟨s,hs,pair⟩ := a.left
  obtain ⟨t,ht,b⟩ := F.seen G eq a.iS a.jS a.kS a.ij a.ik a.jk
    ⟨s,hs,pair _ a.kS a.ik a.jk⟩
  exact ⟨t,ht,a.paired G eq ht b⟩

lemma Signal.agrees (a : F.Signal i j k) (G : Frontier M S)
    (eq : N.support = M.support) : G.Signal i j k := by
  refine ⟨a.iS,a.jS,a.kS,a.ij,a.ik,a.jk,?_,a.attain G eq,a.flip.attain G eq,
    a.transported G eq,a.flip.transported G eq⟩
  intro t ht
  have lo : 3 ≤ ({i,j,k} : Finset X).card := by simp [a.ij,a.ik,a.jk]
  obtain ⟨s,hs,e⟩ := match_on eq.symm lo (card_le_three.trans (by decide)) ht
  rcases a.split _ hs with z|z
  · left
    exact a.paired G eq ht ((G.restrict_triple F a.iS a.jS a.kS a.ij a.ik
      (by simp) (by simp) (by simp) e).mpr (z _ a.kS a.ik a.jk))
  right
  exact a.flip.paired G eq ht ((G.restrict_triple F a.iS a.kS a.jS a.ik a.ij
    (by simp) (by simp) (by simp) e).mpr (z _ a.jS a.ij a.jk.symm))

end Frontier

end

end SampledNetwork
