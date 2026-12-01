import PosteriorAmalgamation.Defs

namespace PosteriorAmalgamation
namespace Tree

@[simp] theorem map_map (f : α → β) (g : β → γ) (t : Tree α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp [map, hl, hr]

@[simp] theorem prune_map (f : β → Option γ) (g : α → β) (t : Tree α) :
    prune f (t.map g) = prune (fun x => f (g x)) t := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp [map, prune, hl, hr]

@[simp] theorem prune_some (f : α → β) (t : Tree α) :
    prune (fun x => some (f x)) t = some (t.map f) := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp [prune, hl, hr, join, map]

@[simp] theorem prune_none (t : Tree α) :
    prune (fun _ : α => (none : Option β)) t = none := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp [prune, hl, hr, join]

@[simp] theorem count_join [DecidableEq α] (l r : Option (Tree α)) (a : α) :
    optionCount (join l r) a = optionCount l a + optionCount r a := by
  cases l <;> cases r <;> simp [join, optionCount, count]

/-- Taxon pruning preserves the multiplicity of every retained label. -/
theorem prune_count [DecidableEq α] [DecidableEq β] (f : α → Option β)
    (a : α) (b : β) (h : ∀ x, f x = some b ↔ x = a) (t : Tree α) :
    optionCount (prune f t) b = count t a := by
  induction t with
  | leaf x =>
    cases hx : f x with
    | none =>
      have hxa : x ≠ a := by
        intro he
        have := (h x).mpr he
        simp [hx] at this
      simp [prune, hx, optionCount, count, hxa]
    | some y =>
      have he : y = b ↔ x = a := by simpa [hx] using h x
      simp [prune, hx, optionCount, count, he]
  | fork l r hl hr => simpa [prune, count] using congrArg₂ Nat.add hl hr

theorem Same.count_eq [DecidableEq α] {s t : Tree α} (h : Same s t) (a : α) :
    count s a = count t a := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fork _ _ ih₁ ih₂ => simp [count, ih₁, ih₂]
  | swap => simp [count, Nat.add_comm]

end Tree
namespace Decor

@[simp] theorem decode_prepend (c : C → α) (f : P → Tree α)
    {t : Tree C} (p : P) (d : Decor P t) :
    decode c f (prepend p d) = Tree.fork (f p) (decode c f d) := by
  cases t <;> rfl

@[simp] theorem select_append [DecidableEq ι] (i : ι) (xs ys : List (ι × P)) :
    select i (xs ++ ys) = select i xs ++ select i ys := by
  simp [select]

@[simp] theorem select_block [DecidableEq ι] (i j : ι) (xs : List P) :
    select i (xs.map (fun p => (j,p))) = if j = i then xs else [] := by
  induction xs with
  | nil => simp [select]
  | cons a xs ih =>
    by_cases h : j = i
    · subst j
      simp [select] at ih ⊢
      exact ih
    · simp [select, h, ih]

theorem select_tagged_absent [DecidableEq ι] {i : ι} (xs : List ι)
    (f : ι → List P) (hi : i ∉ xs) : select i (tagged xs f) = [] := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have hji : j ≠ i := by intro h; exact hi (by simp [h])
    have hix : i ∉ xs := fun h => hi (by simp [h])
    simpa [tagged, hji] using ih hix

theorem select_tagged [DecidableEq ι] {i : ι} (xs : List ι)
    (f : ι → List P) (hn : xs.Nodup) (hi : i ∈ xs) :
    select i (tagged xs f) = f i := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    have hnx := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst j
      change select i ((f i).map (fun p => (i,p)) ++ tagged xs f) = f i
      rw [select_append, select_block, if_pos rfl,
        select_tagged_absent xs f hnx.1, List.append_nil]
    · have hix : i ∈ xs := by simpa [hji, Ne.symm hji] using hi
      simpa [tagged, hji] using ih hnx.2 hix

/-- Exact simultaneous retraction, for any number of petals. -/
theorem project_assemble [DecidableEq ι] (xs : List ι) (hn : xs.Nodup)
    (i : ι) (hi : i ∈ xs) {t : Tree C} (d : ι → Decor P t) :
    project i (assemble xs d) = d i := by
  induction t with
  | leaf c => exact select_tagged xs d hn hi
  | fork l r hl hr =>
    change (select i (tagged xs (fun j => (d j).1)),
      project i (assemble xs (fun j => (d j).2.1)),
      project i (assemble xs (fun j => (d j).2.2))) = d i
    rw [select_tagged xs (fun j => (d j).1) hn hi, hl, hr]
    rcases d i with ⟨stem, dl, dr⟩
    rfl


private theorem prune_hang [DecidableEq ι] (i : ι) (xs : List (ι × Tree A))
    (t : Tree (C ⊕ (ι × A))) (u : Tree (C ⊕ A))
    (h : Tree.prune (keep i) t = some u) :
    Tree.prune (keep i)
      (hang (fun z => z.2.map (fun a => Sum.inr (z.1,a))) xs t) =
      some (hang (Tree.map Sum.inr) (select i xs) u) := by
  induction xs with
  | nil => exact h
  | cons z xs ih =>
    rcases z with ⟨j,v⟩
    change Tree.join (Tree.prune (keep i) (v.map (fun a => Sum.inr (j,a))))
        (Tree.prune (keep i) (hang (fun z => z.2.map (fun a => Sum.inr (z.1,a))) xs t)) = _
    rw [ih]
    by_cases hji : j = i
    · subst j
      have hselect : select i ((i,v) :: xs) = v :: select i xs := by simp [select]
      rw [hselect]
      simp [Tree.prune_map, keep, Tree.join, hang]
    · have hselect : select i ((j,v) :: xs) = select i xs := by simp [select, hji]
      rw [hselect]
      simp [Tree.prune_map, keep, Tree.join, hji]

/-- The coordinate projection is literal taxon pruning on decoded binary trees. -/
theorem prune_decode [DecidableEq ι] (i : ι) {t : Tree C}
    (d : Decor (ι × Tree A) t) :
    Tree.prune (keep i)
      (decode Sum.inl (fun z => z.2.map (fun a => Sum.inr (z.1,a))) d) =
      some (decode Sum.inl (Tree.map Sum.inr) (project i d)) := by
  induction t with
  | leaf c =>
    apply prune_hang
    rfl
  | fork l r hl hr =>
    apply prune_hang
    simp [Tree.prune, hl, hr, Tree.join]

/-- A concrete binary supertree for every common-core tuple, with no taxon-count bound. -/
theorem sunflower_gluing [DecidableEq ι] (xs : List ι) (hn : xs.Nodup)
    {t : Tree C} (d : ι → Decor (Tree A) t) (i : ι) (hi : i ∈ xs) :
    Tree.prune (keep i)
      (decode Sum.inl (fun z => z.2.map (fun a => Sum.inr (z.1,a))) (assemble xs d)) =
      some (decode Sum.inl (Tree.map Sum.inr) (d i)) := by
  rw [prune_decode, project_assemble xs hn i hi]

end Decor

/-- Completeness of the attachment coordinates up to unordered child orientation. -/
theorem decompose_same (t : Tree (C ⊕ A)) :
    Tree.Same (decompose t).decode t := by
  induction t with
  | leaf a => cases a <;> exact Tree.Same.refl _
  | fork l r hl hr =>
    cases el : decompose l with
    | privateOnly a =>
      cases er : decompose r with
      | privateOnly b =>
        simp only [decompose, el, er, Decomposed.decode, Tree.map]
        exact Tree.Same.fork (by simpa [el, Decomposed.decode] using hl)
          (by simpa [er, Decomposed.decode] using hr)
      | shared t d =>
        simp only [decompose, el, er, Decomposed.decode, Decor.decode_prepend]
        exact Tree.Same.fork (by simpa [el, Decomposed.decode] using hl)
          (by simpa [er, Decomposed.decode] using hr)
    | shared t d =>
      cases er : decompose r with
      | privateOnly b =>
        simp only [decompose, el, er, Decomposed.decode, Decor.decode_prepend]
        apply Tree.Same.trans (Tree.Same.swap _ _)
        exact Tree.Same.fork (by simpa [el, Decomposed.decode] using hl)
          (by simpa [er, Decomposed.decode] using hr)
      | shared u e =>
        simp only [decompose, el, er, Decomposed.decode, Decor.decode, Decor.hang, List.foldr_nil]
        exact Tree.Same.fork (by simpa [el, Decomposed.decode] using hl)
          (by simpa [er, Decomposed.decode] using hr)

/-- Decomposition computes the literal restriction to the shared core. -/
theorem decompose_core (t : Tree (C ⊕ A)) :
    Tree.prune (fun x => match x with | Sum.inl c => some c | Sum.inr _ => none) t =
      (decompose t).core := by
  induction t with
  | leaf x => cases x <;> rfl
  | fork l r hl hr =>
    cases el : decompose l <;> cases er : decompose r <;>
      simp [decompose, el, er, Decomposed.core] at hl hr ⊢ <;>
      simp [Tree.prune, hl, hr, Tree.join]

end PosteriorAmalgamation
