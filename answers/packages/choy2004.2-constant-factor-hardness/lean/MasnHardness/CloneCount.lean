module

public import MasnHardness.Replicate
public import MasnHardness.LiteralScore

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {f : Slot q ≃ Clone X} {h : Loopless E} {hq : 0 < q}
  {S : Finset (Slot q)}

open LiteralCase

def color (f : Slot q ≃ Clone X) (S : Finset (Slot q)) (b : Bool) :=
  S.filter fun x => (f x).2.2 = b

def project (f : Slot q ≃ Clone X) (S : Finset (Slot q)) (b : Bool) :=
  (color f S b).image (fun i => (f i).1)

omit [Fintype X] [DecidableEq X] in
lemma fiber (m : Free (replicate f h hq) S) (b : Bool)
    {i j : Slot q} (u : i ∈ color f S b) (v : j ∈ color f S b) :
    ¬ E (f i).1 (f j).1 ∧ (f i).2 = (f j).2 := by
  obtain ⟨x,r⟩ := mem_filter.mp u
  obtain ⟨y,t⟩ := mem_filter.mp v
  have n : ¬conflict E (f i) (f j) :=
    fun g => m i x j y ((relation_iff f h i j).mpr g)
  simp only [conflict,r,t,iff_true,not_or,not_not] at n
  exact ⟨n.1,Prod.ext n.2 (r.trans t.symm)⟩

omit [Fintype X] in
lemma projection (m : Free (replicate f h hq) S) (b : Bool) :
    Independent E (project f S b) ∧ (project f S b).card = (color f S b).card := by
  constructor
  · intro x u y v
    obtain ⟨i,p,rfl⟩ := mem_image.mp u
    obtain ⟨j,r,rfl⟩ := mem_image.mp v
    exact (fiber m b p r).1
  · exact card_image_iff.mpr fun _ u _ v e => f.injective (Prod.ext e (fiber m b u v).2)

omit [DecidableEq X] in
lemma indep_le {S : Finset X} (m : Independent E S) : S.card ≤ independence E := by
  unfold independence
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),m⟩)

omit [Fintype X] in
lemma project_size (m : Free (replicate f h hq) S) :
    S.card = (project f S false).card + (project f S true).card := by
  rw [(projection m _).2,(projection m _).2]
  have u : color f S false ∪ color f S true = S := by
    ext i
    cases e : (f i).2.2 <;> simp [color,e]
  have d : Disjoint (color f S false) (color f S true) := by
    exact disjoint_left.mpr fun _ a b =>
      Bool.false_ne_true ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  rw [← card_union_of_disjoint d,u]

lemma replicate_le (f : Slot q ≃ Clone X) (h : Loopless E) (hq : 0 < q) :
    optimum (replicate f h hq) ≤ 2 * independence E := by
  obtain ⟨S,m,k⟩ := independent_set (replicate f h hq)
  rw [← k,project_size m,two_mul]
  exact Nat.add_le_add (indep_le (projection m _).1) (indep_le (projection m _).1)

def twins (f : Slot q ≃ Clone X) (x : X × Bool) : Slot q :=
  f.symm (x.1,x.2,x.2)

omit [Fintype X] [DecidableEq X] in
lemma twins_inj (f : Slot q ≃ Clone X) : Function.Injective (twins f) := by
  intro x y e
  obtain ⟨g,k⟩ := Prod.mk.inj (f.symm.injective e)
  exact Prod.ext g (Prod.mk.inj k).1

omit [Fintype X] [DecidableEq X] in
lemma twins_free (f : Slot q ≃ Clone X) (h : Loopless E) (hq : 0 < q)
    {S : Finset X} (m : Independent E S) :
    Free (replicate f h hq) ((S ×ˢ univ).image (twins f)) := by
  intro i p j g e
  obtain ⟨⟨x,b⟩,r,rfl⟩ := mem_image.mp p
  obtain ⟨⟨y,d⟩,s,rfl⟩ := mem_image.mp g
  have z := (relation_iff f h _ _).mp e
  have w : ¬ E x y := m _ (mem_product.mp r).1 _ (mem_product.mp s).1
  simp only [twins,Equiv.apply_symm_apply,conflict,w,false_or] at z
  exact iff_not_self z.symm

lemma exact_replicate (f : Slot q ≃ Clone X) (h : Loopless E) (hq : 0 < q) :
    optimum (replicate f h hq) = 2 * independence E := by
  refine le_antisymm (replicate_le f h hq) ?_
  obtain ⟨S,k,g⟩ := Finset.exists_mem_eq_sup (univ.powerset.filter (Independent E))
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Independent]⟩⟩ card
  have p := twins_free f h hq (mem_filter.mp k).2
  have l := le_sup (f:=Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),p⟩)
  rw [card_image_of_injective _ (twins_inj f),card_product,card_univ,Fintype.card_bool,mul_comm] at l
  unfold independence
  rw [g]
  exact l

omit [Fintype X] [DecidableEq X] in
lemma clean_copy (f : Slot q ≃ Clone X) (h : Loopless E) (hq : 0 < q) :
    Clean (replicate f h hq) :=
  fun _ k => conflict_no h _ ((relation_iff f h _ _).mp k)

/-- `thm:literal-gap` The copied graph gives exact score twice the independence number plus one. -/
theorem Proof.literal_gap {X : Type} [Fintype X] [DecidableEq X]
    {E : X → X → Prop} {q : ℕ} (h : Loopless E) (hq : 0 < q) (f : Slot q ≃ Clone X) :
    let W := LiteralCase.replicate f h hq
    let N := LiteralCase.frameNet (univ : Finset (Slot q))
    let M := LiteralCase.tower W
    (Labels N).card = 4 * Fintype.card X + 1 ∧
    StrictOpt N M = 2 * independence E + 1 ∧
    ∀ (T : Network ℕ (Option (Slot q))) (K : Finset (Option (Slot q))),
      Literal N M T K →
      ∃ B : Finset X, Independent E B ∧ (Labels T).card ≤ 2 * B.card + 1 := by
  dsimp only
  have c := clean_copy f h hq
  obtain ⟨_,_,n,_,_,_,g⟩ := Proof.literal_score _ c
  refine ⟨?_,?_,?_⟩
  · rw [n,card_univ,Fintype.card_option,Fintype.card_congr f]
    simp [Clone]
    ring
  · rw [g,exact_replicate]
  · intro T K m
    have a := literal_free _ c m
    have b := some_card (Labels T)
    rw [project_size a] at b
    rcases le_total (project f (options (Labels T)) false).card
      (project f (options (Labels T)) true).card with l|l
    · exact ⟨_,(projection a true).1,by omega⟩
    · exact ⟨_,(projection a false).1,by omega⟩

end
end MasnHardnessChallenge
