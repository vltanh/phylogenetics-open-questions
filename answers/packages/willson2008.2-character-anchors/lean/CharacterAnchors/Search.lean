module

public import CharacterAnchors.Bound

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n k : ℕ} {N T : Network n} {D : Table k} {l : Fin k → Fin n} {r : Fin k}

lemma network_eq (r : T.root = N.root) (a : T.arcs = N.arcs) (o : T.observed = N.observed)
    (m : T.mutated = N.mutated) (z : T.origin = N.origin) : T = N := by
  cases T
  cases N
  congr

lemma common_support (obs : T.observed = N.observed)
    (sample : ∀ a ∈ N.observed, T.mutated a = N.mutated a) (i : ℕ) :
    support T i = support N i := by
  ext a
  rw [mem_support,mem_support,obs]
  exact and_congr_right fun ha => by rw [sample a ha]

lemma present_iff {i : ℕ} :
    i ∈ N.observed.biUnion N.mutated ↔ (support N i).Nonempty := by
  simp [mem_biUnion,Finset.Nonempty]

theorem uniqueDecoration {n : ℕ} {N T : Network n} (h : SimpleHomoplasy N)
    (root : T.root = N.root) (arcs : T.arcs = N.arcs) (obs : T.observed = N.observed)
    (sample : ∀ a ∈ N.observed, T.mutated a = N.mutated a) : decorate T = N := by
  have seen : T.observed.biUnion T.mutated = N.observed.biUnion N.mutated := by
    rw [obs]
    exact biUnion_congr rfl sample
  have supp := common_support obs sample
  apply network_eq (T:=decorate T) (N:=N) root arcs obs
  · funext v
    ext i
    simp only [decorate,mem_filter,seen,supp]
    have id := observedGenome (v:=v) (i:=i) h
    unfold LastCommon NormalPath Normal Parents Anc Arc at *
    rw [arcs]
    exact ⟨fun z => id.mpr z.2,fun z => ⟨present_iff.mpr (visible h z),id.mp z⟩⟩
  funext v
  ext i
  simp only [decorate,mem_filter,seen,supp,present_iff]
  rw [observedOrigin h]
  unfold LastCommon Anc Arc
  rw [arcs]

lemma shape_sub (fit : Fits r D N l) (v : Fin n) (hv : v ∈ N.observed) :
    (shape r D l (Parents N)).mutated v = N.mutated v := by
  rw [fit.2.2.1] at hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  rw [fit.2.2.2.1]
  have t : univ.filter (fun x => l x = l a) = {a} := by
    ext x
    simp [fit.1.eq_iff]
  change (univ.filter fun x => l x = l a).biUnion D = _
  rw [t,singleton_biUnion]

lemma from_parents (N : Network n) : (univ.filter fun e : Fin n × Fin n =>
    e.1 ∈ Parents N e.2) = N.arcs := by
  ext ⟨a,b⟩
  simp [Arc]

lemma fits_decoration (fit : Fits r D N l) :
    decorate (shape r D l (Parents N)) = N :=
  uniqueDecoration fit.2.2.2.2.1 fit.2.1.symm (from_parents N) fit.2.2.1.symm (shape_sub fit)

lemma supports_in_table (fit : Fits r D N l) : (signatures N).card ≤ (types D).card := by
  let f := fun U : Finset (Fin k) => U.image l
  suffices signatures N ⊆ (types D).image f from (card_le_card this).trans card_image_le
  intro S hS
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
  obtain ⟨v,hv,iv⟩ := mem_biUnion.mp hi
  rw [fit.2.2.1] at hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  rw [fit.2.2.2.1] at iv
  refine mem_image.mpr ⟨_,mem_image.mpr
    ⟨i,mem_biUnion.mpr ⟨a,mem_univ _,iv⟩,rfl⟩,?_⟩
  ext v
  rw [mem_support,fit.2.2.1]
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    rw [fit.2.2.2.1]
    exact ⟨mem_image_of_mem _ (mem_univ b),(mem_filter.mp hb).2⟩
  rintro ⟨hv,iv⟩
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  rw [fit.2.2.2.1] at iv
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ b,iv⟩)

lemma fits_bound (fit : Fits r D N l) : n ≤ limit D := by
  obtain ⟨_,a,b⟩ := vertexBounds fit.2.2.2.2.1 fit.2.2.2.2.2.1 fit.2.2.2.2.2.2
  have c := supports_in_table fit
  have size : N.observed.card ≤ k := by
    rw [fit.2.2.1]
    exact card_image_le.trans (by simp)
  unfold limit
  omega

theorem exactSearch {k : ℕ} (r : Fin k) (D : Table k) (property : Test k) :
    Search r D property ↔ ∃ n, ∃ N : Network n, ∃ l, Fits r D N l ∧ property n N l := by
  constructor
  · rintro ⟨n,_,l,_,P,_,fit,result⟩
    exact ⟨n,_,l,fit,result⟩
  rintro ⟨n,N,l,fit,result⟩
  have mem : Parents N ∈ choices n := by
    simp only [choices,mem_filter,mem_univ,decide_eq_true_eq,true_and]
    exact fit.2.2.2.2.2.1
  refine ⟨n,mem_range.mpr (Nat.lt_succ_of_le (fits_bound fit)),l,mem_univ _,_,mem,?_⟩
  dsimp only
  rw [fits_decoration fit]
  exact ⟨fit,result⟩

theorem exactRecognition {k : ℕ} (r x p q : Fin k) (D : Table k) :
    Certified r x p q D ↔
    (∃ n, ∃ N : Network n, ∃ l, Fits r D N l) ∧
    (∀ n, ∀ N : Network n, ∀ l, Fits r D N l →
      Hybrid N (l x) ∧ Parents N (l x) = {l p,l q}) := by
  rw [Certified,exactSearch,exactSearch]
  constructor
  · rintro ⟨⟨n,N,l,fit,_⟩,no⟩
    refine ⟨⟨n,N,l,fit⟩,?_⟩
    intro m T f good
    by_contra bad
    exact no ⟨m,T,f,good,bad⟩
  rintro ⟨⟨n,N,l,fit⟩,all⟩
  refine ⟨⟨n,N,l,fit,all n N l fit⟩,?_⟩
  rintro ⟨m,T,f,good,bad⟩
  exact bad (all m T f good)

end CharacterAnchors
