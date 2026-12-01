module
public import HierarchyTree

@[expose] public section
namespace QuartetPenalty.AnchorTree
open Finset
variable {X : Type*} [DecidableEq X]

def Resolved (H : Family X) (q : Fin 4 ↪ X) := ∃ S∈H, (selected S q).card=2
def Binary (H : Family X) := ∀ q : Fin 4 ↪ X, Resolved H q

private theorem top_count {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι→ℤ)
    (inj : Set.InjOn f I) {k : ℕ} (small : k=1 ∨ k=2) (enough : k≤I.card) :
    ∃ i∈I, (I.filter (fun j => f i ≤ f j)).card=k := by
  have ne : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj,top⟩ := exists_max_image I f ne
  rcases small with rfl|rfl
  · refine ⟨j,hj,?_⟩
    have e : I.filter (fun t => f j≤f t)={j} := by
      ext t
      simp only [mem_filter,mem_singleton]
      exact ⟨fun ⟨h,d⟩ => inj h hj (le_antisymm (top t h) d),fun eq => by subst t; exact ⟨hj,le_rfl⟩⟩
    simp [e]
  · have ne' : (I.erase j).Nonempty := card_pos.mp (by rw [card_erase_of_mem hj];omega)
    obtain ⟨i,hi,bound⟩ := exists_max_image (I.erase j) f ne'
    obtain ⟨ij,ii⟩ := mem_erase.mp hi
    have e : I.filter (fun t => f i≤f t)={i,j} := by
      ext t
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨ht,le⟩
        by_cases tj : t=j
        · exact Or.inr tj
        · exact Or.inl (inj ht ii (le_antisymm (bound t (mem_erase.mpr ⟨tj,ht⟩)) le))
      · rintro (rfl|rfl)
        · exact ⟨ii,le_rfl⟩
        · exact ⟨hj,top i ii⟩
    exact ⟨i,ii,by simp [e,ij]⟩

/-- Rooted caterpillar on G, stored by its terminal suffixes and the stem edge. -/
def twig (G : Finset X) (f : X→ℤ) : Family X :=
  insert G (G.image fun v => G.filter (fun x => f v≤f x))

theorem twig_sub {G : Finset X} {f : X→ℤ} {A : Finset X} (h:A∈twig G f) : A⊆G := by
  rcases mem_insert.mp h with rfl|e
  · rfl
  · obtain ⟨_,_,rfl⟩ := mem_image.mp e; exact filter_subset ..

theorem twig_laminar (G : Finset X) (f : X→ℤ) : Laminar (twig G f) := by
  intro A a B b
  rcases mem_insert.mp a with rfl|m
  · exact Or.inr (Or.inl (twig_sub b))
  rcases mem_insert.mp b with rfl|n
  · exact Or.inl (twig_sub a)
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  obtain ⟨j,_,rfl⟩ := mem_image.mp n
  rcases le_total (f i) (f j) with le|le
  · exact Or.inr (Or.inl (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le.trans (mem_filter.mp h).2⟩))
  · exact Or.inl (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le.trans (mem_filter.mp h).2⟩)

private theorem twig_resolves (G : Finset X) (f : X→ℤ) (inj:Set.InjOn f G)
    (q : Fin 4 ↪ X) (enough : 2≤(selected G q).card) :
    ∃ S∈twig G f, (selected S q).card = 2 := by
  let I := selected G q
  have injq : Set.InjOn (f ∘ q) I :=
    fun _ a _ b h => q.injective (inj (mem_filter.mp a).2 (mem_filter.mp b).2 h)
  obtain ⟨i,hi,card⟩ := top_count I _ injq (Or.inr rfl) enough
  refine ⟨G.filter (fun x => f (q i)≤f x),mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mp hi).2),?_⟩
  have e : selected (G.filter (fun x => f (q i)≤f x)) q = I.filter (fun j => (f ∘ q) i ≤ (f ∘ q) j) := by
    ext j; simp [selected,I]
  rwa [e]

def orderedEnds (W Z U : Finset X) (lr:Disjoint W Z) (lo:Disjoint W U) (ro:Disjoint Z U)
    (f:X→ℤ) : Ends X where
  left := W
  right := Z
  ordinary := U
  lr := lr
  lo := lo
  ro := ro
  base := twig W f ∪ twig Z f
  left_edge := mem_union_left _ (mem_insert_self ..)
  right_edge := mem_union_right _ (mem_insert_self ..)
  contained S h := (mem_union.mp h).elim (fun m => Or.inl (twig_sub m)) (fun m => Or.inr (twig_sub m))
  hierarchy A a B b := by
    rcases mem_union.mp a with h|h <;> rcases mem_union.mp b with j|j
    · exact twig_laminar W f _ h _ j
    · exact Or.inr (Or.inr (lr.mono (twig_sub h) (twig_sub j)))
    · exact Or.inr (Or.inr (lr.symm.mono (twig_sub h) (twig_sub j)))
    · exact twig_laminar Z f _ h _ j

theorem ends_resolve (W Z U : Finset X) (lr:Disjoint W Z) (lo:Disjoint W U) (ro:Disjoint Z U)
    (f:X→ℤ) (inj:Function.Injective f) (q:Fin 4 ↪ X)
    (many : 2≤(selected W q).card ∨ 2≤(selected Z q).card) :
    Resolved (orderedEnds W Z U lr lo ro f).base q := by
  rcases many with h|h
  · obtain ⟨S,s,c⟩ := twig_resolves W f inj.injOn q h
    exact ⟨S,mem_union_left _ s,c⟩
  · obtain ⟨S,s,c⟩ := twig_resolves Z f inj.injOn q h
    exact ⟨S,mem_union_right _ s,c⟩

private theorem disjoint_selected {A B : Finset X} (dis:Disjoint A B) (q:Fin 4 ↪ X) :
    Disjoint (selected A q) (selected B q) := disjoint_left.mpr
      (fun _ a b => disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2)

theorem strict_spine [Fintype X] (E : Ends X) (f : X→ℤ) (inj:Set.InjOn f E.ordinary)
    (full : E.left∪E.right∪E.ordinary=univ)
    (ends : ∀q:Fin 4↪X, (2≤(selected E.left q).card ∨ 2≤(selected E.right q).card) → Resolved E.base q) :
    Binary (caterpillar E f) := by
  intro q
  classical
  let W := selected E.left q
  let Z := selected E.right q
  let U := selected E.ordinary q
  by_cases many : 2≤W.card ∨ 2≤Z.card
  · obtain ⟨A,m,len⟩ := ends q many
    exact ⟨A,mem_union_left _ m,len⟩
  have union : W∪Z∪U=univ := by
    ext i
    have h : q i∈E.left∪E.right∪E.ordinary := full ▸ mem_univ _
    simpa only [mem_univ,iff_true,mem_union,W,Z,U,selected,mem_filter,true_and] using h
  have wz : Disjoint W Z := disjoint_selected E.lr q
  have wu : Disjoint W U := disjoint_selected E.lo q
  have zu : Disjoint Z U := disjoint_selected E.ro q
  have size : W.card+Z.card+U.card=4 := by
    rw [←card_union_of_disjoint wz,←card_union_of_disjoint (disjoint_union_left.mpr ⟨wu,zu⟩),union]
    decide
  have injq : Set.InjOn (f ∘ q) U := fun _ a _ b h =>
    q.injective (inj (mem_filter.mp a).2 (mem_filter.mp b).2 h)
  obtain ⟨i,hi,card⟩ := top_count U _ injq (k:=2-Z.card) (by omega) (by omega)
  let S := suffix E f (f (q i))
  have belongs : S∈caterpillar E f := mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hi).2)
  refine ⟨S,belongs,?_⟩
  have e : selected S q = Z ∪ U.filter (fun j => (f ∘ q) i ≤ (f ∘ q) j) := by
    ext j; simp [selected,Z,U,S,suffix]
  rw [e,card_union_of_disjoint (zu.mono_right (filter_subset ..)),card]
  omega

/-- A two-against-two edge split chooses exactly one of the three quartet tests. -/
theorem has_resolution_iff (H : Family X) (q : Fin 4 ↪ X) :
    Resolved H q ↔ outcome H (q 0) (q 1) (q 2) (q 3) ≠ .star := by
  classical
  have finite (S : Finset (Fin 4)) : S.card=2 ↔
      divides S 0 2 3 1 ∨ divides S 0 3 2 1 ∨ divides S 0 1 2 3 := by
    revert S; unfold divides; decide +kernel
  have mask (A : Finset X) : (selected A q).card=2 ↔
      divides A (q 0) (q 2) (q 3) (q 1) ∨ divides A (q 0) (q 3) (q 2) (q 1) ∨
      divides A (q 0) (q 1) (q 2) (q 3) := by
    simpa only [divides,selected,mem_filter,mem_univ,true_and] using finite (selected A q)
  unfold Resolved outcome displays
  simp only [mask]
  split_ifs <;> simp_all <;> grind

omit [DecidableEq X] in
/-- Laminar edge splits cannot give two incompatible resolutions on the same four labels. -/
theorem incompatible_resolutions (H : Family X) (lam : Laminar H) (a b c d : X)
    (first : displays H a b c d) : ¬ displays H a c b d := by
  rintro ⟨B, hB, g⟩
  obtain ⟨A, hA, f⟩ := first
  rcases lam A hA B hB with sub | sub | dis
  · rcases f with ⟨a1,b1,c1,d1⟩|⟨a1,b1,c1,d1⟩ <;>
      rcases g with ⟨a2,c2,b2,d2⟩|⟨a2,c2,b2,d2⟩ <;> first
        | exact a2 (sub a1) | exact b2 (sub b1) | exact c2 (sub c1) | exact d2 (sub d1)
  · rcases f with ⟨a1,b1,c1,d1⟩|⟨a1,b1,c1,d1⟩ <;>
      rcases g with ⟨a2,c2,b2,d2⟩|⟨a2,c2,b2,d2⟩ <;> first
        | exact a1 (sub a2) | exact b1 (sub b2) | exact c1 (sub c2) | exact d1 (sub d2)
  · rcases f with ⟨a1,b1,c1,d1⟩|⟨a1,b1,c1,d1⟩ <;>
      rcases g with ⟨a2,c2,b2,d2⟩|⟨a2,c2,b2,d2⟩ <;> first
        | exact disjoint_left.mp dis a1 a2 | exact disjoint_left.mp dis b1 b2
        | exact disjoint_left.mp dis c1 c2 | exact disjoint_left.mp dis d1 d2

end QuartetPenalty.AnchorTree
