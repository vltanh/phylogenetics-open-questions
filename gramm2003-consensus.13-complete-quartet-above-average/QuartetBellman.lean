module
public import UniformQuartet

@[expose] public section
namespace CompleteQuartets.Bellman
open Finset
open Relabelling (mask)
variable {X : Type*} [DecidableEq X]

abbrev Mask := Finset (Fin 4)

def paired (A : Mask) : Bool := decide (A = {0,1} ∨ A = {2,3})

/-- At this vertex taxa 2 and 3 lie in one sector and 0 and 1 in the other two. -/
def vertex (A B : Mask) : ℕ :=
  let C := univ \ (A ∪ B)
  let matchAt := fun (P Q R : Mask) =>
    (2 ∈ P ∧ 3 ∈ P) ∧ ((0 ∈ Q ∧ 1 ∈ R) ∨ (1 ∈ Q ∧ 0 ∈ R))
  if matchAt A B C ∨ matchAt B C A ∨ matchAt C A B then 1 else 0

private def consistent (A : Mask) (hit : Bool) : Prop :=
  A.card ≤ 2 → hit = paired A

private instance (A : Mask) (v : Bool) : Decidable (consistent A v) := by
  unfold consistent; infer_instance

private def inside (A : Mask) (hit : Bool) : ℕ := if hit && decide (A ≠ {2,3}) then 1 else 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem combine (A B : Mask) (x y : Bool)
    (dis : Disjoint A B) (hx : consistent A x) (hy : consistent B y) :
    let hits := paired (A ∪ B) || x || y
    consistent (A ∪ B) hits ∧
      inside (A ∪ B) hits = inside A x + inside B y + vertex A B := by
  revert A B x y
  decide +kernel

private theorem paired_iff (S : Finset X) (q : Vote X) :
    paired (mask S q) = true ↔ cut S q := by
  have fin (A : Mask) : paired A = true ↔ cut A (Function.Embedding.refl (Fin 4)) := by
    revert A; unfold cut; decide +kernel
  rw [fin]; simp [mask,cut]

private theorem mask_join (A B : Finset X) (q : Vote X) :
    mask (A ∪ B) q = mask A q ∪ mask B q := by ext; simp [mask]

/-- The accumulated charge for one row in the rooted subtree. -/
def visits (q : Vote X) : Tree X → ℕ
  | .leaf _ => 0
  | .fork l r => visits q l + visits q r + vertex (mask (leaves l) q) (mask (leaves r) q)

private theorem invariant (q : Vote X) (t : Tree X) (ht : Proper t) :
    ∃ hit : Bool, (hit = true ↔ shows q t) ∧ consistent (mask (leaves t) q) hit ∧
      inside (mask (leaves t) q) hit = visits q t := by
  induction t with
  | leaf x =>
    let A := mask {x} q
    have small : A.card ≤ 1 := Finset.card_le_one.mpr (fun _ hi _ hj =>
      q.injective ((mem_singleton.mp (mem_filter.mp hi).2).trans (mem_singleton.mp (mem_filter.mp hj).2).symm))
    refine ⟨paired A,paired_iff {x} q,fun _ => rfl,?_⟩
    have emptyCharge (B : Mask) (h : B.card ≤ 1) : inside B (paired B) = 0 := by
      revert B; decide +kernel
    exact emptyCharge A small
  | fork l r il ir =>
    obtain ⟨x,hx,cx,ex⟩ := il ht.1
    obtain ⟨y,hy,cy,ey⟩ := ir ht.2.1
    have dis : Disjoint (mask (leaves l) q) (mask (leaves r) q) :=
      disjoint_left.mpr (fun _ hi hj => disjoint_left.mp ht.2.2 (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    obtain ⟨hc,he⟩ := combine _ _ _ _ dis cx cy
    refine ⟨paired (mask (leaves l) q ∪ mask (leaves r) q) || x || y,?_,?_,?_⟩
    · simp only [Bool.or_eq_true,←mask_join,paired_iff,hx,hy,shows,or_assoc]
    · simpa only [leaves,mask_join] using hc
    · simpa only [leaves,mask_join,ex,ey,visits] using he

attribute [local instance] Classical.propDecidable

/-- A displayed quartet contributes exactly once to the sum of vertex charges. -/
theorem counted_once [Fintype X] (q : Vote X) (t : Tree X) (ht : Proper t)
    (full : leaves t = univ) : visits q t = if shows q t then 1 else 0 := by
  classical
  obtain ⟨hit,h,_,e⟩ := invariant q t ht
  have m : mask (leaves t) q = univ := by simp [mask,full]
  have neq : (univ : Mask) ≠ {2,3} := by decide
  rw [m] at e
  cases hit <;> simp_all [inside]

section
variable [Fintype X]

/-- Sum of the vote charges determined exclusively by the two child taxon sets. -/
def charge (B : Complete X) (L R : Finset X) : ℕ :=
  ∑ q ∈ B.rows, vertex (mask L q) (mask R q)

def total (B : Complete X) : Tree X → ℕ
  | .leaf _ => 0
  | .fork l r => total B l + total B r + charge B (leaves l) (leaves r)

private theorem sum_visits (B : Complete X) (t : Tree X) :
    total B t = ∑ q ∈ B.rows, visits q t := by
  induction t with
  | leaf x => simp [total,visits]
  | fork l r il ir => simp only [total,il,ir,charge,visits,sum_add_distrib]

theorem total_eq_score (B : Complete X) (t : Tree X) (ht : Proper t)
    (full : leaves t = univ) : total B t = score B (some t) := by
  classical
  rw [sum_visits]
  simp only [counted_once _ _ ht full,Finset.sum_boole,score,showsO,Nat.cast_id]
  congr 1

end

def splits (S : Finset X) : Finset (Finset X) :=
  S.powerset.filter fun A => A.Nonempty ∧ (S \ A).Nonempty

private theorem mem_splits {S A : Finset X} :
    A ∈ splits S ↔ A ⊆ S ∧ A.Nonempty ∧ (S \ A).Nonempty := by simp [splits]

private theorem disjoint_rest (S A : Finset X) : Disjoint A (S \ A) :=
  disjoint_left.mpr (fun _ h ha => (mem_sdiff.mp ha).2 h)

private theorem parts_lt {S A : Finset X} (h : A ∈ splits S) :
    A.card < S.card ∧ (S \ A).card < S.card := by
  obtain ⟨sub,first,second⟩ := mem_splits.mp h
  have ca := card_union_of_disjoint (disjoint_rest S A)
  rw [union_sdiff_of_subset sub] at ca
  have := first.card_pos
  have := second.card_pos
  omega

private theorem leaves_ne (t : Tree X) : (leaves t).Nonempty := by
  induction t with
  | leaf x => exact singleton_nonempty x
  | fork l r ih _ => exact ih.mono subset_union_left

private theorem rest_of_union {A R : Finset X} (h : Disjoint A R) :
    (A ∪ R) \ A = R := by
  ext i
  simp only [mem_sdiff,mem_union]
  exact ⟨fun ⟨e,n⟩ => e.resolve_left n,fun m => ⟨Or.inr m,fun n => disjoint_left.mp h n m⟩⟩

variable [Fintype X]

/-- Subset Bellman value with space for at most n consecutive recursive steps. -/
def best (B : Complete X) : ℕ → Finset X → ℕ
  | 0, _ => 0
  | n+1, S => (splits S).sup fun A => best B n A + best B n (S \ A) + charge B A (S \ A)

theorem total_le_best (B : Complete X) (n : ℕ) (t : Tree X) (ht : Proper t)
    (size : (leaves t).card ≤ n) : total B t ≤ best B n (leaves t) := by
  induction n generalizing t with
  | zero => have := (leaves_ne t).card_pos; omega
  | succ n ih =>
    cases t with
    | leaf x => exact Nat.zero_le _
    | fork l r =>
      have er := rest_of_union ht.2.2
      have candidate : leaves l ∈ splits (leaves l ∪ leaves r) :=
        mem_splits.mpr ⟨subset_union_left,leaves_ne l,er.symm ▸ leaves_ne r⟩
      obtain ⟨cl,cr⟩ := parts_lt candidate
      rw [er] at cr
      change (leaves l ∪ leaves r).card ≤ n+1 at size
      have il := ih l ht.1 (by omega)
      have ir := ih r ht.2.1 (by omega)
      change total B l + total B r + _ ≤ (splits (leaves l ∪ leaves r)).sup _
      apply le_sup_of_le candidate
      change _ ≤ best B n (leaves l) + best B n ((leaves l ∪ leaves r) \ leaves l) + charge B (leaves l) ((leaves l ∪ leaves r) \ leaves l)
      rw [er]
      omega

theorem best_attained (B : Complete X) (n : ℕ) (S : Finset X) (hs : S.Nonempty)
    (size : S.card ≤ n) : ∃ t : Tree X, Proper t ∧ leaves t = S ∧ total B t = best B n S := by
  induction n generalizing S with
  | zero => have := hs.card_pos; omega
  | succ n ih =>
    by_cases one : S.card ≤ 1
    · have ec : S.card = 1 := by have := hs.card_pos; omega
      obtain ⟨x,rfl⟩ := card_eq_one.mp ec
      have noSplit : splits {x} = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro A m
        obtain ⟨small,_⟩ := parts_lt m
        have pos := (mem_splits.mp m).2.1.card_pos
        simp only [card_singleton] at small
        omega)
      exact ⟨.leaf x,trivial,rfl,by simp [total,best,noSplit]⟩
    · obtain ⟨x,hx⟩ := hs
      have choice : ({x}:Finset X) ∈ splits S := mem_splits.mpr
        ⟨singleton_subset_iff.mpr hx,singleton_nonempty x,sdiff_nonempty_of_card_lt_card (by simpa using Nat.lt_of_not_ge one)⟩
      obtain ⟨A,ha,high⟩ := sup_mem_of_nonempty (f := fun A => best B n A +
          best B n (S \ A) + charge B A (S \ A)) ⟨_,choice⟩
      have m := mem_splits.mp ha
      obtain ⟨cl,cr⟩ := parts_lt ha
      obtain ⟨l,hl,el,vl⟩ := ih A m.2.1 (by omega)
      obtain ⟨r,hr,er,vr⟩ := ih (S \ A) m.2.2 (by omega)
      refine ⟨.fork l r,⟨hl,hr,?_⟩,?_,?_⟩
      · rw [el,er]; exact disjoint_rest S A
      · simpa only [leaves,el,er] using union_sdiff_of_subset m.1
      · simpa only [total,vl,vr,el,er,best] using high

/-- A maximizing table entry reconstructs an optimal proper binary tree on the whole taxon set. -/
theorem optimal_score (B : Complete X) [Nonempty X] :
    ∃ t : Tree X, Proper t ∧ leaves t = univ ∧
      score B (some t) = best B (Fintype.card X) univ ∧
      ∀ u : Tree X, Proper u → leaves u = univ → score B (some u) ≤ score B (some t) := by
  obtain ⟨t,ht,ft,v⟩ := best_attained B (Fintype.card X) univ univ_nonempty (by simp)
  rw [total_eq_score B t ht ft] at v
  refine ⟨t,ht,ft,v,?_⟩
  intro u hu fu
  have bound := total_le_best B (Fintype.card X) u hu (by simp [fu])
  rwa [total_eq_score B u hu fu,fu,←v] at bound


/-- Sufficient fuel gives a value depending only on the subset. -/
theorem best_stable (B : Complete X) {n m : ℕ} (S : Finset X) (hs : S.Nonempty)
    (hn : S.card ≤ n) (hm : S.card ≤ m) : best B n S = best B m S := by
  obtain ⟨t,ht,et,vt⟩ := best_attained B n S hs hn
  obtain ⟨u,hu,eu,vu⟩ := best_attained B m S hs hm
  have a := total_le_best B m t ht (et.symm ▸ hm)
  have b := total_le_best B n u hu (eu.symm ▸ hn)
  rw [et,vt] at a
  rw [eu,vu] at b
  exact le_antisymm a b

omit [Fintype X] in
theorem ordered_candidates (D : Finset X) :
    (∑ S ∈ D.powerset, S.powerset.card) = 3^D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [sum_powerset_insert hx,card_insert_of_notMem hx,pow_succ]
    have double : (∑ S ∈ D.powerset, (insert x S).powerset.card) =
        (∑ S ∈ D.powerset, S.powerset.card)*2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S hS
      simp [card_insert_of_notMem (notMem_mono (mem_powerset.mp hS) hx),pow_succ]
    rw [double,ih]
    omega

omit [Fintype X] in
theorem split_work (D : Finset X) : (∑ S ∈ D.powerset, (splits S).card) ≤ 3^D.card := by
  rw [←ordered_candidates D]
  exact sum_le_sum (fun S _ => card_le_card (filter_subset _ _))

end CompleteQuartets.Bellman
