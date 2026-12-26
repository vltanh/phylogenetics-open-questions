module
public import GhostSurvival.Marginals

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

/-- Equality of the ratio curves determines every mass on a finite set of ages. -/
theorem finite_profile_injective {X : Type} (M : PureRoot X) (S : Finset ℝ)
    (weights : ℝ → ℝ) (old : ∀ g ∈ S, M.root < g)
    (zero : ∀ t ≥ M.root, ∑ g ∈ S, weights g * transformed M (min t g) = 0) :
    ∀ g ∈ S, weights g = 0 := by
  by_contra! diff
  let T := S.filter fun g => weights g ≠ 0
  have ne : T.Nonempty := by
    obtain ⟨g,hg,h⟩ := diff
    exact ⟨g,mem_filter.mpr ⟨hg,h⟩⟩
  obtain ⟨g,hg,max⟩ := exists_max_image T id ne
  obtain ⟨mem,w⟩ := mem_filter.mp hg
  let U := insert M.root (S.filter fun x => x < g)
  have root : M.root ∈ U := mem_insert_self _ _
  obtain ⟨s,hs,last⟩ := exists_max_image U id ⟨_,root⟩
  have bound : M.root ≤ s := last _ root
  have lt : s < g := by
    rcases mem_insert.mp hs with rfl|x
    · exact old g mem
    exact (mem_filter.mp x).2
  have kill (x) (hx : x ∈ S) (neq : x ≠ g) :
      weights x * transformed M (min g x) - weights x * transformed M (min s x) = 0 := by
    by_cases a : weights x = 0
    · simp [a]
    have upper : x ≤ g := max x (mem_filter.mpr ⟨hx,a⟩)
    have under : x ≤ s := last x (mem_insert_of_mem (mem_filter.mpr ⟨hx,lt_of_le_of_ne upper neq⟩))
    rw [min_eq_right upper,min_eq_right under,sub_self]
  have c := congrArg₂ (fun x y : ℝ => x-y) (zero g (old g mem).le) (zero s bound)
  rw [← sum_sub_distrib,sum_eq_single_of_mem g mem kill,min_self,min_eq_left lt.le,
    ← mul_sub,sub_self] at c
  exact (mul_ne_zero w (sub_pos.mpr (axis_strict M bound (old g mem).le lt)).ne') c

section
variable {X : Type} [DecidableEq X]

lemma clean_pair [Fintype X] (size : 3 ≤ Fintype.card X) (x : X) :
    ∃ p : Pair X, x ∉ p.val := by
  obtain ⟨P,hp,s⟩ := exists_subset_card_eq (s:=univ.erase x) (n:=2)
    (by rw [card_erase_of_mem (mem_univ _),card_univ];omega)
  exact ⟨⟨P,s⟩,fun h => (mem_erase.mp (hp h)).1 rfl⟩

lemma hit_pair (x : X) (ha : ∃ p : Pair X, x ∉ p.val) :
    ∃ q : Pair X, x ∈ q.val := by
  obtain ⟨p,_⟩ := ha
  obtain ⟨y,_,diff⟩ := exists_mem_ne (s:=p.val) (by rw [p.property];decide) x
  exact ⟨⟨{x,y},card_pair diff.symm⟩,mem_insert_self _ _⟩

lemma clean_ratio (A : BasalMixture X) (q : Pair X) (hq : A.recipient ∉ q.val)
    (t : ℝ) (ht : A.base.root < t) :
    rootNormalized (mixedSurvival A) A.base.root q t = A.base.ancestral t := by
  have h := mixed_normalized A q t ht
  exact le_antisymm (not_lt.mp (fun bad => hq (h.2.mpr bad))) h.1

private lemma ratio_min (A B : BasalMixture X)
    (same : mixedSurvival A = mixedSurvival B) (eq : A.base.root = B.base.root)
    (clean : ∃ q : Pair X, B.recipient ∉ q.val)
    (t : ℝ) (ht : A.base.root < t) : A.base.ancestral t ≤ B.base.ancestral t := by
  obtain ⟨q,hq⟩ := clean
  have h := (mixed_normalized A q t ht).1
  rw [same,eq,clean_ratio B q hq t (eq ▸ ht)] at h
  exact h

private lemma support_eq (A B : BasalMixture X)
    (same : mixedSurvival A = mixedSurvival B)
    (root : A.base.root = B.base.root) (recip : A.recipient = B.recipient)
    (tail : ∀ t ≥ A.base.root, A.base.ancestral t = B.base.ancestral t)
    (p : Pair X) (hp : A.recipient ∈ p.val) : A.mass = B.mass := by
  let S := A.ages ∪ B.ages
  have old (g) (hg : g ∈ S) : A.base.root < g := by
    rcases mem_union.mp hg with a|b
    · exact A.older _ a
    rw [root]
    exact B.older _ b
  have sum (t : ℝ) (ht : A.base.root ≤ t) :
      ∑ g ∈ S, (A.mass g - B.mass g) * transformed A.base (min t g) = 0 := by
    have x := centered_profile A p hp t ht
    have y := centered_profile B p (recip ▸ hp) t (root ▸ ht)
    rw [same,tail t ht,root,y] at x
    have z : ∀ g ∈ B.ages, B.mass g * transformed B.base (min t g) =
        B.mass g * transformed A.base (min t g) := by
      intro g hg
      rw [transformed,transformed,tail _ (le_min ht (old g (mem_union_right _ hg)).le)]
    have a := sum_subset (f:=fun g => A.mass g * transformed A.base (min t g))
      (show A.ages ⊆ S from subset_union_left) (fun g _ hg => by simp [A.outside _ hg])
    have b := sum_subset (f:=fun g => B.mass g * transformed A.base (min t g))
      (show B.ages ⊆ S from subset_union_right) (fun g _ hg => by simp [B.outside _ hg])
    simp only [sub_mul,sum_sub_distrib]
    rw [← a,← b,← sum_congr rfl z,x,sub_self]
  funext g
  by_cases mem : g ∈ S
  · exact sub_eq_zero.mp (finite_profile_injective A.base S _ old sum g mem)
  rw [A.outside g (fun h => mem (mem_union_left _ h)),
    B.outside g (fun h => mem (mem_union_right _ h))]

omit [DecidableEq X] in
private lemma extend (A : BasalMixture X) (S : Finset ℝ) (sub : A.ages ⊆ S)
    (f : ℝ → ℝ) :
    ∑ g ∈ A.ages, A.mass g * f g = ∑ g ∈ S, A.mass g * f g :=
  sum_subset sub (fun g _ h => by simp [A.outside g h])

private lemma recover_native (A B : BasalMixture X)
    (same : mixedSurvival A = mixedSurvival B)
    (root : A.base.root = B.base.root) (recip : A.recipient = B.recipient)
    (tail : ∀ t ≥ A.base.root, A.base.ancestral t = B.base.ancestral t)
    (w : A.mass = B.mass) : A.base.native = B.base.native := by
  let S := A.ages ∪ B.ages
  have sa : A.ages ⊆ S := subset_union_left
  have sb : B.ages ⊆ S := subset_union_right
  have eq : A.total = B.total := by
    unfold BasalMixture.total
    rw [sum_subset sa (f:=A.mass) (fun g _ hg => A.outside _ hg),
      sum_subset sb (f:=B.mass) (fun g _ hg => B.outside _ hg),w]
  funext p t
  have e := congrFun (congrFun same p) t
  rw [mixedSurvival,mixedSurvival,recip] at e
  by_cases h : B.recipient ∈ p.val
  · have paths : (∑ g ∈ A.ages, A.mass g * route A.base g t) =
        ∑ g ∈ B.ages, B.mass g * route B.base g t := by
      rw [extend A S sa (fun g => route A.base g t),extend B S sb (fun g => route B.base g t)]
      apply sum_congr rfl
      intro g hg
      have age : A.base.root ≤ g := by
        rcases mem_union.mp hg with z|z
        · exact (A.older _ z).le
        rw [root]
        exact (B.older _ z).le
      rw [route,route,w,tail g age]
      split
      · rfl
      rename_i h
      rw [tail t (age.trans (le_of_not_ge h))]
    rw [ite_eq_left h,ite_eq_left h,paths,eq] at e
    exact mul_left_cancel₀ (sub_pos.mpr B.subunit).ne' (add_right_cancel e)
  · simpa [h] using e
end

theorem mixture_identifiable {X : Type} [DecidableEq X] [Fintype X]
    (size : 3 ≤ Fintype.card X) (A B : BasalMixture X)
    (ha : rootAttained A.base) (hb : rootAttained B.base)
    (same : mixedSurvival A = mixedSurvival B) :
    A.base.onset = B.base.onset ∧ A.base.root = B.base.root ∧
    A.recipient = B.recipient ∧ A.mass = B.mass ∧
    A.base.native = B.base.native ∧
    ∀ t ≥ A.base.root, A.base.ancestral t = B.base.ancestral t := by
  have onsets : A.base.onset = B.base.onset := by
    funext p
    have f (t) : A.base.onset p < t ↔ B.base.onset p < t := by
      rw [← mixed_onsets A p,← mixed_onsets B p,same]
    exact le_antisymm (not_lt.mp (fun h => lt_irrefl _ ((f _).mpr h)))
      (not_lt.mp (fun h => lt_irrefl _ ((f _).mp h)))
  have root : A.base.root = B.base.root := by
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact le_antisymm (hp ▸ onsets.symm ▸ B.base.onset_le p)
      (hq ▸ onsets ▸ A.base.onset_le q)
  have a := clean_pair size A.recipient
  have b := clean_pair size B.recipient
  have tail (t) (ht : A.base.root ≤ t) : A.base.ancestral t = B.base.ancestral t := by
    rcases ht.eq_or_lt with rfl|g
    · rw [A.base.ancestral_at_root,root,B.base.ancestral_at_root]
    exact le_antisymm (ratio_min A B same root b _ g)
      (ratio_min B A same.symm root.symm a _ (root ▸ g))
  have recpt : A.recipient = B.recipient := by
    by_contra bad
    obtain ⟨P,un⟩ := a
    obtain ⟨x,hx,diff⟩ := exists_mem_ne (s:=P.val) (by rw [P.property];decide) B.recipient
    have ne : A.recipient ≠ x := fun eq => un (eq ▸ hx)
    let q : Pair X := ⟨{A.recipient,x},card_pair ne⟩
    obtain ⟨t,ht⟩ := exists_gt A.base.root
    have high := (mixed_normalized A q t ht).2.mp (mem_insert_self _ _)
    have miss : B.recipient ∉ q.val := by simp [q,Ne.symm bad,diff.symm]
    rw [same,root,tail t ht.le,clean_ratio B q miss t (root ▸ ht)] at high
    exact lt_irrefl _ high
  obtain ⟨q,hq⟩ := hit_pair _ a
  have w := support_eq A B same root recpt tail q hq
  exact ⟨onsets,root,recpt,w,recover_native A B same root recpt tail w,tail⟩

end GhostSurvivalProof
