module

public import SignedParsimony.StructureDefs
public import SignedParsimony.HybridTerms

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {label : Character} {u v a b h k : ℕ} {e f : Arc}

lemma pair_flip (p : parentPair N (u,v) h) : parentPair N (v,u) h :=
  ⟨p.1,p.2.trans (pair_comm _ _)⟩

lemma triangle_rev : triangle N v u ↔ triangle N u v := or_comm

lemma mixed_rev : mixedAt N label v u ↔ mixedAt N label u v := by
  constructor <;> rintro ⟨h,he,hc⟩ <;> exact ⟨h,pair_flip he,hc⟩

lemma mixed_ordered :
    mixedAt N label (ordered u v).1 (ordered u v).2 ↔ mixedAt N label u v := by
  unfold ordered
  split
  · exact Iff.rfl
  exact mixed_rev

lemma pair_ordered (p : parentPair N (u,v) h) : parentPair N (ordered u v) h :=
  ⟨p.1,p.2.trans (ordered_set _ _).symm⟩

lemma first_arc (p : parentPair N e h) : (e.1,h) ∈ N.arcs :=
  parent_iff.mp (p.2.symm ▸ mem_insert_self ..)

lemma last_arc (p : parentPair N e h) : (e.2,h) ∈ N.arcs :=
  parent_iff.mp (p.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))

lemma pair_free (s : SemiSimplex N) (p : parentPair N e h) :
    e.1 ∈ free N ∧ e.2 ∈ free N ∧ e.1 ≠ e.2 := by
  refine ⟨retic_parent s p.1 (parent_iff.mpr (first_arc p)),
    retic_parent s p.1 (parent_iff.mpr (last_arc p)),?_⟩
  intro he
  have hc : (N.parents h).card = 2 := (mem_filter.mp p.1).2
  rw [p.2,he] at hc
  simp at hc

lemma unique_pair (t : N.TreeChild) (p : parentPair N e h) (q : parentPair N e k) : h = k :=
  one_retic_child t p.1 q.1 (first_arc p) (first_arc q)

lemma near_iff (s : SemiSimplex N) (p : parentPair N (u,v) h) : near N h ↔ triangle N u v := by
  refine ⟨?_,fun he => ⟨u,v,p.2,he⟩⟩
  rintro ⟨x,y,eq,t⟩
  have pe : ({u,v} : Finset ℕ) = {x,y} := p.2.symm.trans eq
  have hu : u ∈ ({x,y} : Finset ℕ) := by rw [← pe]; simp
  have hv : v ∈ ({x,y} : Finset ℕ) := by rw [← pe]; simp
  have ne : u ≠ v := (pair_free s p).2.2
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    first | exact (ne rfl).elim | exact t | exact triangle_rev.mp t

lemma color_bound (s : SemiSimplex N) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates)
    (hh : h ∈ N.reticulations) :
    let c := (hasColor N label h 1 : ℤ) + hasColor N label h 0
    (c = 1 ∨ c = 2) ∧ (c = 2 ↔ hasColor N label h 0 = 1 ∧ hasColor N label h 1 = 1) := by
  obtain ⟨v,hl,q⟩ := tree_leaf s.1 (mem_filter.mp hh).1
  have hv : v ∈ pendant N h := mem_filter.mpr ⟨(mem_filter.mp hl).1,q⟩
  have hit : hasColor N label h (label v) = 1 := ite_eq_left ⟨v,hv,hl,rfl⟩
  have bit (i) : hasColor N label h i = 0 ∨ hasColor N label h i = 1 := by
    unfold hasColor
    split <;> simp
  dsimp
  have := bit 0
  have := bit 1
  rcases state_cases (valid v hl) with h|h <;> rw [h] at hit <;> omega

lemma weight_hit (s : SemiSimplex N) (p : parentPair N e h) (label : Character) :
    (signedReduction N label).weight e =
      (if adjacent N e then 2 else 0) -
        ((hasColor N label h 1 : ℤ) + hasColor N label h 0) := by
  have he : (N.reticulations.filter fun k => N.parents k = {e.1,e.2}) = {h} := by
    ext k
    rw [mem_filter,mem_singleton]
    exact ⟨fun q => unique_pair s.1 q p,fun t => t.symm ▸ p⟩
  unfold signedReduction
  dsimp only
  rw [he,sum_singleton]
  rfl

lemma weight_miss (no : ¬ ∃ h, parentPair N e h) (label : Character) :
    (signedReduction N label).weight e = (if adjacent N e then 2 else 0) := by
  have he : (N.reticulations.filter fun k => N.parents k = {e.1,e.2}) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun k hk => no ⟨k,mem_filter.mp hk⟩
  unfold signedReduction
  dsimp only
  rw [he,sum_empty,sub_zero]
  rfl

lemma weight_sign (s : SemiSimplex N) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates)
    (e : Arc) :
    ((signedReduction N label).weight e < 0 ↔ (∃ h, parentPair N e h) ∧ ¬ adjacent N e) ∧
      (0 < (signedReduction N label).weight e ↔
        adjacent N e ∧ ¬ mixedAt N label e.1 e.2) := by
  by_cases hit : ∃ h, parentPair N e h
  · obtain ⟨h,p⟩ := hit
    have mix : mixedAt N label e.1 e.2 ↔
        hasColor N label h 0 = 1 ∧ hasColor N label h 1 = 1 := by
      refine ⟨?_,fun t => ⟨h,p,t⟩⟩
      rintro ⟨k,q,r⟩
      exact unique_pair s.1 q p ▸ r
    have hb := color_bound s valid p.1
    rw [weight_hit s p,mix]
    have has : ∃ h, parentPair N e h := ⟨h,p⟩
    by_cases a : adjacent N e <;> simp [a,has] <;> omega
  have miss : ¬ mixedAt N label e.1 e.2 := fun ⟨k,q,_⟩ => hit ⟨k,q⟩
  rw [weight_miss hit]
  by_cases a : adjacent N e <;> simp [a,hit,miss]

end SignedParsimony
