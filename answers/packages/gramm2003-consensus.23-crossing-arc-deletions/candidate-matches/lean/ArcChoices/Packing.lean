module
public import ArcChoices.Clauses
@[expose] public noncomputable section
namespace ArcChoices
open scoped Classical
open Finset
variable {n m : ℕ} {A : Word n} {B : Word m} {p q : Cell n m}

theorem component_budget (sizes : List (Nat × Nat)) (n m L b : Nat)
    (hleft : (sizes.map Prod.fst).sum ≤ n) (hright : (sizes.map Prod.snd).sum ≤ m)
    (hcount : b ≤ (sizes.map (fun s => max s.1 s.2)).sum)
    (henough : L ≤ (sizes.map (fun s => min s.1 s.2)).sum) :
    b + L ≤ n + m := by
  have eq : (sizes.map (fun s => max s.1 s.2)).sum +
      (sizes.map (fun s => min s.1 s.2)).sum =
        (sizes.map Prod.fst).sum + (sizes.map Prod.snd).sum := by
    clear hleft hright hcount henough
    induction sizes with
    | nil => simp
    | cons p l ih => simp only [List.map_cons,List.sum_cons]; omega
  omega

theorem stars {α : Type} [DecidableEq α] (A : Word n) (B : Word m)
    (W : Finset (Cell n m)) (f : Cell n m → α)
    (diff : ∀ x y, compatible A B x y → f x ≠ f y)
    (small : ∀ i, (W.filter (fun p => f p = i)).card ≤ 2) :
    ∃ P, Blocks A B W P ∧ P.card ≤ (W.image f).card := by
  let F := fun i => W.filter fun p => f p = i
  refine ⟨(W.image f).image F,⟨?_,?_,?_⟩,card_image_le⟩
  · ext p
    constructor
    · intro h
      obtain ⟨g,hg,hm⟩ := mem_biUnion.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact (mem_filter.mp hm).1
    intro h
    exact mem_biUnion.mpr ⟨F (f p),mem_image_of_mem F (mem_image_of_mem f h),
      mem_filter.mpr ⟨h,rfl⟩⟩
  · intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    refine ⟨card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩,small _,?_⟩
    intro x hx y hy _ u
    exact diff _ _ u ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  intro g hg k hk ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  exact disjoint_left.mpr fun _ a b => ne (congrArg F
    ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))

theorem Blocks.sub {W : Finset (Cell n m)} {P : Finset (Finset (Cell n m))}
    (h : Blocks A B W P) {g} (hg : g ∈ P) : g ⊆ W := by
  intro x hx
  rw [← h.1]
  exact mem_biUnion.mpr ⟨g,hg,hx⟩

theorem component_choice_packing {n m : Nat} (A : Word n) (B : Word m) (L : Nat)
    (C : Finset (Finset (Cell n m))) (hc : C.biUnion id = viable A B L)
    (hd : ∀ W ∈ C, ∀ Z ∈ C, W ≠ Z →
      Disjoint (W.image Prod.fst) (Z.image Prod.fst) ∧
      Disjoint (W.image Prod.snd) (Z.image Prod.snd))
    (hchoice : ∀ W ∈ C,
      (∀ i, (W.filter (fun p => p.1 = i)).card ≤ 2) ∨
      (∀ j, (W.filter (fun p => p.2 = j)).card ≤ 2))
    (hcap : L ≤ ∑ W ∈ C, min (W.image Prod.fst).card (W.image Prod.snd).card) :
    ∃ P, Blocks A B (viable A B L) P ∧ P.card + L ≤ n + m := by
  have loc (W) (hW : W ∈ C) : ∃ P, Blocks A B W P ∧
      P.card ≤ max (W.image Prod.fst).card (W.image Prod.snd).card := by
    rcases hchoice _ hW with h|h
    · obtain ⟨P,u,v⟩ := stars A B W Prod.fst (fun _ _ t => t.different.1) h
      exact ⟨P,u,v.trans (le_max_left _ _)⟩
    obtain ⟨P,u,v⟩ := stars A B W Prod.snd (fun _ _ t => t.different.2) h
    exact ⟨P,u,v.trans (le_max_right _ _)⟩
  choose! F hf hsize using loc
  refine ⟨C.biUnion F,⟨?_,?_,?_⟩,?_⟩
  · rw [← hc]
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨g,⟨W,hW,hg⟩,hp⟩
      exact ⟨W,hW,(hf _ hW).sub hg hp⟩
    rintro ⟨W,hW,hp⟩
    rw [← (hf _ hW).1] at hp
    obtain ⟨g,hg,u⟩ := mem_biUnion.mp hp
    exact ⟨g,⟨W,hW,hg⟩,u⟩
  · intro g hg
    obtain ⟨W,hW,hm⟩ := mem_biUnion.mp hg
    exact (hf _ hW).2.1 _ hm
  · intro g hg h hh ne
    obtain ⟨W,hW,u⟩ := mem_biUnion.mp hg
    obtain ⟨Z,hZ,v⟩ := mem_biUnion.mp hh
    by_cases e : W = Z
    · subst Z
      exact (hf _ hW).2.2 _ u _ v ne
    refine disjoint_left.mpr fun x a b => disjoint_left.mp (hd _ hW _ hZ e).1
      (mem_image_of_mem Prod.fst ((hf _ hW).sub u a))
      (mem_image_of_mem Prod.fst ((hf _ hZ).sub v b))
  have left : ∑ W ∈ C, (W.image Prod.fst).card ≤ n := by
    rw [← card_biUnion (t := fun W => W.image Prod.fst)
      (s := C) (fun W hW Z hZ e => (hd _ hW _ hZ e).1)]
    simpa using card_le_univ (C.biUnion fun W => W.image Prod.fst)
  have right : ∑ W ∈ C, (W.image Prod.snd).card ≤ m := by
    rw [← card_biUnion (t := fun W => W.image Prod.snd)
      (s := C) (fun W hW Z hZ e => (hd _ hW _ hZ e).2)]
    simpa using card_le_univ (C.biUnion fun W => W.image Prod.snd)
  apply le_trans (Nat.add_le_add card_biUnion_le hcap)
  apply le_trans _ (Nat.add_le_add left right)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro W hW
  have h := hsize _ hW
  omega

theorem unary_deficit (n b : Nat) (hn : 3 ≤ n) (hp : 3 * n - 2 ≤ 2 * b) :
    n ≤ 2 * (b - (n-1)) := by
  omega

end ArcChoices
