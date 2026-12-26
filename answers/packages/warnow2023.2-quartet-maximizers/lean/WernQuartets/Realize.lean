module
public import WernQuartets.Extension
public import WernQuartets.Median
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset SimpleGraph
open scoped Classical

namespace Cherry

private lemma base {α : Type} [Fintype α] (R : Rule α) (card : Fintype.card α = 3) :
    Nonempty (Realization R (Option α)) := by
  let l : α ↪ Option α := ⟨some,Option.some_injective α⟩
  refine ⟨starGraph none,l,connected_starGraph _,?_,?_,?_,?_⟩
  · simp [Fintype.card_option,card]
  · intro a
    rw [ncard_neighborSet]
    exact degree_starGraph_of_ne_center (by simp [l])
  · intro v hv
    cases v with
    | none =>
      rw [ncard_neighborSet,degree_starGraph_center,Fintype.card_option,card]
    | some x => exact (hv ⟨x,rfl⟩).elim
  · intro a b c d h _
    have size : ({a,b,c,d} : Finset α).card = 4 := by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
      all_goals simp only [mem_insert,mem_singleton]; grind only [Apart]
    have bound := card_le_univ ({a,b,c,d} : Finset α)
    omega

private lemma construct (n : ℕ) (hn : 3 ≤ n) (α : Type) [Fintype α] (size : Fintype.card α = n)
    (R : Rule α) (co : Coherent R) :
    ∃ (V : Type) (_ : Fintype V), Nonempty (Realization R V) := by
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    by_cases three : n = 3
    · exact ⟨Option α,inferInstance,base R (size.trans three)⟩
    obtain ⟨a,b,ne,pair⟩ := exists_pair (by omega) co
    have pred : Fintype.card {x : α // x ≠ a} = n-1 := by
      rw [Fintype.card_subtype_compl (fun x => x = a),Fintype.card_subtype_eq,size]
    obtain ⟨V,i,⟨T⟩⟩ := ih (n-1) (by omega) (by omega) _ pred _
      (subtype_coherent co (fun x => x ≠ a))
    exact ⟨V ⊕ Bool,inferInstance,Realization.extend (by omega) co ne pair T⟩

private lemma tree {α V : Type} [Fintype α] [Fintype V] (hn : 3 ≤ Fintype.card α)
    {R : Rule α} (T : Realization R V) : T.graph.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨T.connected,?_⟩
  let L := univ.image T.leaf
  have count : L.card = Fintype.card α := by
    rw [show L = _ from rfl,card_image_of_injective _ T.leaf.injective,card_univ]
  have formula (v : V) : T.graph.degree v + (if v ∈ L then 2 else 0) = 3 := by
    rw [← ncard_neighborSet]
    split
    next h =>
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      rw [T.tips]
    next h =>
      rw [T.forks v (by simpa [L,Set.mem_range] using h)]
  have sum := sum_congr (s₁ := univ) rfl (fun v _ => formula v)
  have filter_eq : (univ.filter fun v => v ∈ L) = L := by ext; simp
  rw [sum_add_distrib,sum_degrees_eq_twice_card_edges,edgeFinset_card,sum_ite,
    filter_eq,sum_const,count,sum_const_zero,sum_const,card_univ] at sum
  simp only [smul_eq_mul] at sum
  have c := T.count
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

private lemma transported {V : Type} {s : ℕ} (e : V ≃ Fin s) {G : SimpleGraph V}
    {a b c d : V} (mark : Cut G a b c d) :
    Cut (G.comap e.symm) (e a) (e b) (e c) (e d) := by
  obtain ⟨f,h,left,right,diff⟩ := mark
  refine ⟨f ∘ e.symm,?_,by simpa,by simpa,by simpa⟩
  intro x y z w edge1 edge2 p q
  have result := h (e.symm x) (e.symm y) (e.symm z) (e.symm w) edge1 edge2 p q
  simpa using result

private lemma cut_display {n s : ℕ} {T : TaxonTree n s} {a b c d : Fin n}
    (mark : Cut T.graph (T.leaf a) (T.leaf b) (T.leaf c) (T.leaf d)) :
    disjointPaths T a b c d := by
  obtain ⟨f,h,left,right,diff⟩ := mark
  rintro v ⟨⟨p,sp,mp⟩,⟨q,sq,mq⟩⟩
  exact diff (left.trans (((h.along p sp left mp).symm.trans (h.along q sq right mq)).trans
    right.symm))

private lemma profile_eq {n s : ℕ} {R : Rule (Fin n)} (co : Coherent R)
    (T : TaxonTree n s)
    (positive : ∀ a b c d, Apart a b c d → R a b c d → disjointPaths T a b c d) :
    asProfile R = displayed T := by
  ext q
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  have ap : Apart a b c d := apart_quartet q
  change R a b c d ↔ disjointPaths T a b c d
  refine ⟨positive _ _ _ _ ap,?_⟩
  intro p
  rcases co.total ap with yes|bad|bad
  · exact yes
  · exact (display_thin T ap p (positive _ _ _ _ (by grind only [Apart]) bad)).elim
  · exact (display_thin T (show Apart a b d c by grind only [Apart]) p.swap.flip.swap
      (positive _ _ _ _ (by grind only [Apart]) bad)).elim

private lemma pack {n : ℕ} (hn : 3 ≤ n) (R : Rule (Fin n)) (co : Coherent R)
    {V : Type} [Fintype V] (T : Realization R V) : asProfile R ∈ binaryProfiles n := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card V = 2*n-2 by rw [T.count,Fintype.card_fin])
  let G := T.graph.comap e.symm
  let l := T.leaf.trans e.toEmbedding
  have tr : G.IsTree := (Iso.comap e.symm T.graph).isTree_iff.mpr (tree (by simpa) T)
  have deg (v) : WernQuartets.degree G v = (T.graph.neighborSet (e.symm v)).ncard :=
    Set.ncard_preimage_of_injective_subset_range (s := T.graph.neighborSet (e.symm v))
      e.symm.injective (fun x _ => e.symm.surjective x)
  have fork (v) (h : v ∉ Set.range l) : WernQuartets.degree G v = 3 := by
    rw [deg]
    apply T.forks
    rintro ⟨a,eq⟩
    exact h ⟨a,show e (T.leaf a) = v by rw [eq,e.apply_symm_apply]⟩
  have tip (v) : v ∈ Set.range l ↔ WernQuartets.degree G v = 1 := by
    constructor
    · rintro ⟨a,rfl⟩
      rw [deg,show l a = e (T.leaf a) from rfl,e.symm_apply_apply,T.tips]
    · intro h
      by_contra absent
      rw [fork _ absent] at h
      contradiction
  let U : TaxonTree n (2*n-2) := ⟨G,tr,l,tip,fun v hv => (fork v hv).ge⟩
  refine ⟨U,fork,profile_eq co U ?_⟩
  intro a b c d ap p
  exact cut_display (transported e (T.cuts a b c d ap p))

end Cherry

lemma realize {n : ℕ} (hn : 4 ≤ n) (R : Rule (Fin n)) (co : Coherent R) :
    asProfile R ∈ binaryProfiles n := by
  obtain ⟨V,i,⟨T⟩⟩ := Cherry.construct n (by omega) (Fin n) (Fintype.card_fin n) R co
  exact Cherry.pack (by omega) R co T

end WernQuartets
