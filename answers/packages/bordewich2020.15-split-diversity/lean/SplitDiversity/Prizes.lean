module
public import SplitDiversity.Rotation
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m t : ℕ}

theorem two_flip_recognition (B : Sides n m) (a : Fin n) :
    (∃ flips, Load (oriented B flips) 2) ↔
    ∃ flips : Finset (Fin m), flips.card ≤ 2 ∧ Load (oriented (away B a) flips) 2 := by
  constructor
  · rintro ⟨f,g⟩
    refine ⟨_,g a,?_⟩
    have eq : oriented (away B a) (univ.filter fun i => a ∈ oriented B f i) =
        oriented B f := by
      funext i
      ext x
      have aeq : i ∈ univ.filter (fun j => a ∈ oriented B f j) ↔ a ∈ oriented B f i :=
        by simp only [mem_filter,mem_univ,true_and]
      rw [oriented,show (if i ∈ univ.filter (fun j => a ∈ oriented B f j) then univ \ away B a i else away B a i) = (if a ∈ oriented B f i then univ \ away B a i else away B a i) by simp only [aeq]]
      by_cases e : i ∈ f <;> by_cases h : a ∈ B i <;> simp [oriented,away,e,h]
    rw [eq];exact g
  rintro ⟨f,_,g⟩
  let s := univ.filter fun i => ¬ (i ∈ f ↔ a ∈ B i)
  refine ⟨s,?_⟩
  have eq : oriented B s = oriented (away B a) f := by
    funext i
    ext x
    by_cases e : i ∈ f <;> by_cases h : a ∈ B i <;> simp [oriented,away,e,h,s]
  rw [eq];exact g

theorem assign_prizes (items : Fin t → Finset (Fin m)) (h : ∀ x, (items x).card ≤ 2)
    (Y : Finset (Fin t)) : ∃ M, Matching items M ∧ M.card ≤ Y.card ∧ M.biUnion id = Earn items Y := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Matching],by simp,by simp [Earn]⟩
  | @insert x Y hx ih =>
    obtain ⟨M,b,c,e⟩ := ih
    let a := items x \ Earn items Y
    have sub : a ⊆ items x := sdiff_subset
    have eq : Earn items (insert x Y) = a ∪ Earn items Y := by
      ext u
      simp [Earn,a]
    rw [eq]
    by_cases n : a.Nonempty
    · refine ⟨insert a M,⟨?_,?_⟩,?_,by simp [e]⟩
      · intro u mu
        rcases mem_insert.mp mu with rfl|m
        · exact ⟨n,(card_le_card sub).trans (h _),x,sub⟩
        exact b.1 _ m
      · have d (u) (m : u ∈ M) : Disjoint a u := by
          apply disjoint_left.mpr
          intro v mv p
          apply (mem_sdiff.mp mv).2
          rw [←e];exact mem_biUnion.mpr ⟨_,m,p⟩
        intro u mu v mv ne
        rcases mem_insert.mp mu with rfl|p <;> rcases mem_insert.mp mv with rfl|q
        · contradiction
        · exact d _ q
        · exact (d _ p).symm
        exact b.2 u p v q ne
      rw [card_insert_of_notMem hx]
      exact (card_insert_le ..).trans (by omega)
    exact ⟨M,b,c.trans (card_le_card (subset_insert ..)),by rw [not_nonempty_iff_eq_empty.mp n,empty_union,e]⟩

theorem matching_threshold (items : Fin t → Finset (Fin m)) (w : Fin m → ℚ)
    (h : ∀ x, (items x).card ≤ 2) (positive : ∀ i, 0 ≤ w i) (r : ℕ) (v : ℚ) :
    (∃ Y : Finset (Fin t), Y.card ≤ r ∧ v ≤ ∑ u ∈ Earn items Y, w u) ↔
    ∃ M : Finset (Finset (Fin m)), Matching items M ∧ M.card ≤ r ∧
      v ≤ ∑ u ∈ M.biUnion id, w u := by
  constructor
  · rintro ⟨Y,c,p⟩
    obtain ⟨M,g,t,e⟩ := assign_prizes items h Y
    exact ⟨M,g,t.trans c,by rw [e];exact p⟩
  rintro ⟨M,g,c,p⟩
  have each (e) (m : e ∈ M) := (g.1 e m).2.2
  choose f a using each
  let Y := M.attach.image fun e => f e.1 e.2
  refine ⟨Y,(card_image_le.trans (by rw [card_attach];exact c)),p.trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => positive i))⟩
  intro v hv
  obtain ⟨e,me,mv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨f e me,mem_image.mpr ⟨⟨e,me⟩,mem_attach ..,rfl⟩,a e me mv⟩

theorem decomposition (B : Sides n m) (w : Fin m → ℚ) (a : Fin n) (Y : Finset (Fin n))
    (ha : a ∈ Y) : score B w Y =
    (∑ i ∈ univ.filter (fun i => a ∈ B i ∧ Hit B Y i), w i) + ordinaryScore B w a Y := by
  unfold score ordinaryScore
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : a ∈ B i
  · simp [e]
  simp [e,anchored_hits B a Y ha,away]

theorem witness_branches (B : Sides n m) (w : Fin m → ℚ) (positive : ∀ i, 0 ≤ w i)
    (h : Load B 2) (a : Fin n) (Y : Finset (Fin n)) (ha : a ∈ Y) :
    ∃ F ⊆ Y, Branch B a F ∧ F.card ≤ 3 ∧
      ∀ Z : Finset (Fin n), F ⊆ Z → ordinaryScore B w a Y ≤ ordinaryScore B w a Z →
        score B w Y ≤ score B w Z := by
  let S := univ.filter (fun i => a ∈ B i ∧ Hit B Y i)
  have each (i) (m : i ∈ S) : ∃ x, x ∈ Y ∧ x ∉ B i := by
    obtain ⟨u,p⟩ := (mem_filter.mp m).2.2.2
    exact ⟨u,mem_sdiff.mp p⟩
  have : Nonempty (Fin n) := ⟨a⟩
  choose! f g using each
  let W := fun i => if i ∈ S then some (f i) else none
  have card : S.card ≤ 2 := (card_le_card (show S ⊆ _ from
    fun i m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩)).trans (h a)
  refine ⟨insert a (S.image f),insert_subset ha ?_,⟨W,?_,?_⟩,?_,?_⟩
  · intro x m
    obtain ⟨i,p,rfl⟩ := mem_image.mp m
    exact (g i p).1
  · intro i x e
    by_cases m : i ∈ S
    · have z : f i = x := by simpa [W,m] using e
      subst x
      exact ⟨(mem_filter.mp m).2.1,(g _ m).2⟩
    simp [W,m] at e
  · congr 1
    ext x
    simp [W]
  · exact (card_insert_le ..).trans (by have z : (S.image f).card ≤ 2 := card_image_le.trans card;omega)
  intro Z sub le
  have z := sub (mem_insert_self ..)
  rw [decomposition B w a Y ha,decomposition B w a Z z]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => positive i)) le
  intro i m
  have t := (mem_filter.mp m).2.1
  refine mem_filter.mpr ⟨mem_univ _,t,⟨a,mem_inter.mpr ⟨z,t⟩⟩,f i,mem_sdiff.mpr ⟨?_,(g i m).2⟩⟩
  exact sub (mem_insert_of_mem (mem_image_of_mem _ m))

end SplitDiversity
