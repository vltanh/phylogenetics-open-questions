module

public import DiscoErrors.Model

@[expose] public section

namespace DiscoErrors
open DiscoErrors.Tree
variable {A B : Type*}

@[simp] lemma leaves_node (x y : Tree A) : leaves (node x y) = leaves x ++ leaves y := rfl

@[simp] lemma leaves_map (f : B → A) (x : Tree B) :
    leaves (mapTree f x) = (leaves x).map f := by
  induction x <;> simp_all [leaves, mapTree]

lemma Reorder.rfl (x : Tree A) : Reorder x x := by
  induction x with
  | leaf x => exact .leaf _
  | node x y l r => exact .join l r

lemma Reorder.symm {x y : Tree A} (h : Reorder x y) : Reorder y x := by
  induction h with
  | leaf x => exact .leaf _
  | join _ _ l r => exact .join l r
  | swap _ _ l r => exact .swap r l

lemma Reorder.trans {x y z : Tree A} (h : Reorder x y) (k : Reorder y z) : Reorder x z := by
  induction h generalizing z with
  | leaf x => cases k; exact .leaf _
  | join _ _ l r =>
    cases k with
    | join a b => exact .join (l a) (r b)
    | swap a b => exact .swap (l a) (r b)
  | swap _ _ l r =>
    cases k with
    | join a b => exact .swap (l b) (r a)
    | swap a b => exact .join (l b) (r a)

lemma Reorder.perm {x y : Tree A} (h : Reorder x y) : (leaves x).Perm (leaves y) := by
  induction h with
  | leaf x => exact List.Perm.refl _
  | join _ _ l r => exact l.append r
  | swap _ _ l r => exact (l.append r).trans List.perm_append_comm

variable [DecidableEq A]
local notation "S" => speciesSet id

@[simp] lemma support_node (f : B → A) (x y : Tree B) :
    speciesSet f (node x y) = speciesSet f x ∪ speciesSet f y := by
  simp [speciesSet]

@[simp] lemma support_map (f : B → A) (x : Tree B) :
    S (mapTree f x) = speciesSet f x := by simp [speciesSet]

lemma support_ne (f : B → A) (x : Tree B) : (speciesSet f x).Nonempty := by
  induction x with
  | leaf b => exact ⟨f b, by simp [speciesSet, leaves]⟩
  | node x y l _ => rw [support_node]; exact l.mono Finset.subset_union_left

lemma Reorder.supp {x y : Tree B} (h : Reorder x y) (f : B → A) :
    speciesSet f x = speciesSet f y := by
  ext
  simp only [speciesSet, List.mem_toFinset]
  exact (h.perm.map f).mem_iff

def sep (C : Finset A) (a b c d : A) : Prop :=
  (a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨ (a ∉ C ∧ b ∉ C ∧ c ∈ C ∧ d ∈ C)

variable {x y z t : Tree A} {a b c d : A}

lemma displays_node : displays (node x y) a b c d ↔
    sep (S (node x y)) a b c d ∨ displays x a b c d ∨ displays y a b c d := by
  simp only [displays, clades, List.mem_cons, List.mem_append, sep]
  grind

lemma displays_top (h : sep (S x) a b c d) : displays x a b c d := by
  refine ⟨S x, ?_, h⟩
  cases x <;> simp [clades, speciesSet, leaves]

lemma Reorder.display (h : Reorder x y) : displays x a b c d ↔ displays y a b c d := by
  induction h with
  | leaf x => rfl
  | join hx hy l r =>
    rw [displays_node, displays_node, (Reorder.join hx hy).supp id, l, r]
  | swap hx hy l r =>
    rw [displays_node, displays_node, (Reorder.swap hx hy).supp id, l, r]
    tauto

lemma leaf_disjoint (h : (leaves (node x y)).Nodup) : Disjoint (S x) (S y) := by
  simp only [leaves_node, List.nodup_append] at h
  simp only [Finset.disjoint_left, speciesSet, List.mem_toFinset, List.map_id]
  exact fun a i j => h.2.2 a i a j rfl

lemma complementary (h : (leaves (node x y)).Nodup)
    (a' : a ∈ S (node x y)) (b' : b ∈ S (node x y))
    (c' : c ∈ S (node x y)) (d' : d ∈ S (node x y)) (s : sep (S x) a b c d) :
    displays y a b c d := by
  have dis := Finset.disjoint_left.mp (leaf_disjoint h)
  apply displays_top
  simp only [support_node, Finset.mem_union, sep] at *
  grind

lemma inside_child (h : (leaves (node x y)).Nodup)
    (a' : a ∈ S x) (_b' : b ∈ S x) (c' : c ∈ S x) (_d' : d ∈ S x) :
    displays x a b c d ↔ displays (node x y) a b c d := by
  rw [displays_node]
  refine ⟨Or.inr ∘ Or.inl, ?_⟩
  rintro (top | h' | ⟨C,hC,h'⟩)
  · simp [sep,a',c'] at top
  · exact h'
  · have sub : ∀ {t : Tree A}, C ∈ clades t → C ⊆ S t := by
      intro t
      induction t with
      | leaf u =>
        simp [clades, speciesSet, leaves]
        rintro rfl
        exact Or.inr rfl
      | node l r il ir =>
        simp only [clades, List.mem_cons, List.mem_append, support_node]
        rintro (rfl | hl | hr)
        · exact Finset.Subset.refl _
        · exact (il hl).trans Finset.subset_union_left
        · exact (ir hr).trans Finset.subset_union_right
    have dis := Finset.disjoint_left.mp (leaf_disjoint h)
    exact (h'.elim (fun l => dis a' (sub hC l.1)) (fun r => dis c' (sub hC r.2.2.1))).elim

structure Good (T x : Tree A) : Prop where
  nd : (leaves x).Nodup
  sub : S x ⊆ S T
  correct : ∀ a b c d : A, a ∈ S x → b ∈ S x → c ∈ S x → d ∈ S x →
    (displays x a b c d ↔ displays T a b c d)

lemma Good.order (g : Good t x) (p : Reorder x y) : Good t y := by
  refine ⟨p.perm.nodup_iff.mp g.nd, by rw [← p.supp id]; exact g.sub, ?_⟩
  rw [← p.supp id]
  intro a b c d
  rw [← p.display]
  exact g.correct a b c d

lemma Good.left (g : Good t (node x y)) : Good t x := by
  have sub : S x ⊆ S (node x y) := by rw [support_node]; exact Finset.subset_union_left
  refine ⟨(List.nodup_append.mp g.nd).1, sub.trans g.sub, ?_⟩
  intro a b c d h i j k
  exact (inside_child g.nd h i j k).trans (g.correct _ _ _ _ (sub h) (sub i) (sub j) (sub k))

lemma Good.right (g : Good t (node x y)) : Good t y :=
  (g.order (.swap (.rfl _) (.rfl _))).left

lemma Good.rotate (g : Good t (node (node x y) z)) : Good t (node x (node y z)) := by
  have eq : leaves (node x (node y z)) = leaves (node (node x y) z) := by simp
  have eq' : S (node x (node y z)) = S (node (node x y) z) := by simp only [speciesSet, eq]
  have nd := eq.symm ▸ g.nd
  refine ⟨nd, by rw [eq']; exact g.sub, ?_⟩
  intro a b c d h i j k
  have l := h
  have m := i
  have n := j
  have o := k
  rw [eq'] at l m n o
  refine Iff.trans ?_ (g.correct _ _ _ _ l m n o)
  have p := complementary g.nd l m n o
  have aux := Reorder.swap (Reorder.rfl x) (Reorder.rfl (node y z))
  have nd' := aux.perm.nodup_iff.mp nd
  rw [aux.supp id] at h i j k
  have q := complementary nd' h i j k
  rw [displays_node, displays_node (x := node x y), displays_node (x := y),
    displays_node (x := x) (y := y), eq']
  tauto

end DiscoErrors
