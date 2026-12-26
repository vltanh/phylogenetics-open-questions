module

public import ConsistencyGraphs.Model

@[expose] public section

open scoped BigOperators

namespace ConsistencyGraphs

variable {A B R X : Type*}

theorem unique_crossing (x y node : List Bool)
    (hx : ¬ List.IsPrefix x y) (hy : ¬ List.IsPrefix y x) :
    guidePrefix x y = node ↔ oppositeChildren node x y := by
  induction x generalizing y node with
  | nil => simp at hx
  | cons a x ih =>
    cases y with
    | nil => simp at hy
    | cons b y =>
      by_cases h : a = b
      · subst b
        have hxy : ¬ List.IsPrefix x y := by simpa using hx
        have hyx : ¬ List.IsPrefix y x := by simpa using hy
        cases node with
        | nil => cases a <;> simp [guidePrefix, oppositeChildren]
        | cons c node =>
          by_cases hca : c = a
          · subst c
            simpa [guidePrefix, oppositeChildren] using ih y node hxy hyx
          · simp [guidePrefix, oppositeChildren, hca, Ne.symm hca]
      · cases node with
        | nil => cases a <;> cases b <;> simp_all [guidePrefix, oppositeChildren]
        | cons c node =>
          cases a <;> cases b <;> cases c <;> simp_all [guidePrefix, oppositeChildren]

theorem pool_witnesses [Fintype R] (w : R → R → ℝ) (α : R → ℝ)
    (U V : Finset R) :
    pool (library w) α U V =
      pool w α U V + ∑ z : R, pool (fun a b => min (w a z) (w z b)) α U V := by
  simp only [pool, library, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  calc
    (∑ a ∈ U, ∑ b ∈ V, ∑ z, α a * α b * min (w a z) (w z b)) =
        ∑ a ∈ U, ∑ z, ∑ b ∈ V, α a * α b * min (w a z) (w z b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem factor_predecessors (P : Finset A) (Q : Finset B)
    (s : A → B → Score) (g : A → Score) (h : B → Score) :
    predecessorProduct P Q s g h = predecessorStaged P Q s g h := by
  classical
  unfold predecessorProduct predecessorStaged
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply le_trans _ (Finset.le_sup (s := Q) (f := fun b => (P.sup fun a => s a b + g a) + h b) hb)
    change s a b + g a + h b ≤ (P.sup fun a => s a b + g a) + h b
    exact add_le_add (Finset.le_sup (f := fun a => s a b + g a) ha) (le_refl _)
  · apply Finset.sup_le
    intro b hb
    by_cases hp : P.Nonempty
    · obtain ⟨a, ha, hMax⟩ := Finset.exists_mem_eq_sup P hp (fun a => s a b+g a)
      rw [hMax]
      have hab : (a,b) ∈ P.product Q := Finset.mem_product.mpr ⟨ha,hb⟩
      exact Finset.le_sup (f := fun (a,b) => s a b+g a+h b) hab
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hp
      simp [hEmpty]

theorem matched_path_orders {k : ℕ} (E : X → X → Prop) (he : IsAcyclic E)
    (path : Fin k → X) (hpath : ∀ i j, i < j → Relation.TransGen E (path i) (path j))
    (tag : X → Option (Fin k))
    (htag : ∀ x i, tag x = some i → x = path i) :
    ForwardTags E tag := by
  intro x y i j hxi hyj hReach
  have hPath : Relation.TransGen E (path i) (path j) := by
    rwa [← htag x i hxi, ← htag y j hyj]
  rcases lt_trichotomy i j with h | rfl | h
  · exact h
  · exact (he _ hPath).elim
  · exact (he _ (hPath.trans (hpath j i h))).elim

private def liftPath {U V : Type*} (E : U → U → Prop) (label : U → V) (x y : V) : Prop :=
  ∃ a b, Relation.TransGen E a b ∧ label a = x ∧ label b = y

private theorem lift_transitive {U V : Type*} {E : U → U → Prop}
    {label : U → V} (hl : Function.Injective label) :
    ∀ {x y z}, liftPath E label x y → liftPath E label y z → liftPath E label x z := by
  rintro x y z ⟨a, b, hab, ha, hb⟩ ⟨c, d, hcd, hc, hd⟩
  have hbc := hl (hb.trans hc.symm)
  subst c
  exact ⟨a, d, hab.trans hcd, ha, hd⟩

private theorem lift_irreflexive {U V : Type*} {E : U → U → Prop}
    {label : U → V} (hl : Function.Injective label) (he : IsAcyclic E) :
    ∀ x, ¬ liftPath E label x x := by
  rintro x ⟨a, b, hab, ha, hb⟩
  have h := hl (ha.trans hb.symm)
  subst b
  exact he a hab

private theorem left_label_injective {k : ℕ} {l : A → Option (Fin k)} (hl : UniqueTag l) :
    Function.Injective (labelLeft (B := B) l) := by
  intro a b h
  cases ha : l a <;> cases hb : l b <;> simp [labelLeft, ha, hb] at h
  · exact h
  · subst_vars
    exact hl a b _ ha hb

private theorem right_label_injective {k : ℕ} {r : B → Option (Fin k)} (hr : UniqueTag r) :
    Function.Injective (labelRight (A := A) r) := by
  intro a b h
  cases ha : r a <;> cases hb : r b <;> simp [labelRight, ha, hb] at h
  · exact h
  · subst_vars
    exact hr a b _ ha hb

private theorem meeting_label {k : ℕ} {l : A → Option (Fin k)} {r : B → Option (Fin k)}
    {a : A} {b : B} (h : labelLeft l a = labelRight r b) :
    ∃ i, labelLeft (B := B) l a = .shared i := by
  cases ha : l a with
  | none => cases hr : r b <;> simp [labelLeft, labelRight, ha, hr] at h
  | some i => exact ⟨i, by simp [labelLeft, ha]⟩

private theorem ordered_union_acyclic {k : ℕ} {V : Type*} (shared : Fin k → V)
    (L R : V → V → Prop)
    (hL : ∀ {x y z}, L x y → L y z → L x z) (hR : ∀ {x y z}, R x y → R y z → R x z)
    (iL : ∀ x, ¬ L x x) (iR : ∀ x, ¬ R x x)
    (lr : ∀ {a b c}, L a b → R b c → ∃ i, b = shared i)
    (rl : ∀ {a b c}, R a b → L b c → ∃ i, b = shared i)
    (oL : ∀ {i j}, L (shared i) (shared j) → i < j)
    (oR : ∀ {i j}, R (shared i) (shared j) → i < j) :
    IsAcyclic (fun x y => L x y ∨ R x y) := by
  let U (x y : V) := L x y ∨ R x y
  have hProgress {i : Fin k} {v : V} (p : Relation.TransGen U (shared i) v) :
      ∃ j, i ≤ j ∧ U (shared j) v := by
    induction p with
    | single h => exact ⟨i, le_rfl, h⟩
    | tail _ next ih =>
      obtain ⟨j, hij, previous⟩ := ih
      rcases previous with prev | prev <;> rcases next with next | next
      · exact ⟨j, hij, Or.inl (hL prev next)⟩
      · obtain ⟨m, hm⟩ := lr prev next
        rw [hm] at prev next
        exact ⟨m, hij.trans (oL prev).le, Or.inr next⟩
      · obtain ⟨m, hm⟩ := rl prev next
        rw [hm] at prev next
        exact ⟨m, hij.trans (oR prev).le, Or.inl next⟩
      · exact ⟨j, hij, Or.inr (hR prev next)⟩
  have hShared (i : Fin k) : ¬ Relation.TransGen U (shared i) (shared i) := by
    intro h
    obtain ⟨j, hij, hj⟩ := hProgress h
    exact (not_lt_of_ge hij) (hj.elim oL oR)
  have hSplit {x y : V} (path : Relation.TransGen U x y) :
      L x y ∨ R x y ∨ ∃ i, Relation.TransGen U x (shared i) ∧ Relation.ReflTransGen U (shared i) y := by
    induction path with
    | single h => exact h.elim Or.inl (Or.inr ∘ Or.inl)
    | tail previous next ih =>
      rcases ih with prev | prev | ⟨i, front, back⟩
      · rcases next with next | next
        · exact Or.inl (hL prev next)
        · obtain ⟨i, hi⟩ := lr prev next
          rw [hi] at previous next
          exact Or.inr (Or.inr ⟨i, previous, Relation.ReflTransGen.single (Or.inr next)⟩)
      · rcases next with next | next
        · obtain ⟨i, hi⟩ := rl prev next
          rw [hi] at previous next
          exact Or.inr (Or.inr ⟨i, previous, Relation.ReflTransGen.single (Or.inl next)⟩)
        · exact Or.inr (Or.inl (hR prev next))
      · exact Or.inr (Or.inr ⟨i, front, back.tail next⟩)
  intro vertex hCycle
  rcases hSplit hCycle with h | h | ⟨i, front, back⟩
  · exact iL vertex h
  · exact iR vertex h
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp back with h | h
    · exact hShared i (h ▸ front)
    · exact hShared i (h.trans front)

theorem acyclic_quotient {k : ℕ} (E : A → A → Prop) (F : B → B → Prop)
    (l : A → Option (Fin k)) (r : B → Option (Fin k))
    (he : IsAcyclic E) (hf : IsAcyclic F) (hl : UniqueTag l) (hr : UniqueTag r)
    (ol : ForwardTags E l) (orr : ForwardTags F r) :
    IsAcyclic (mergedEdges E F l r) := by
  let L := liftPath E (labelLeft (B := B) l)
  let R := liftPath F (labelRight (A := A) r)
  have left_tag {a : A} {i : Fin k} (h : labelLeft (B := B) l a = .shared i) :
      l a = some i := by
    cases hl : l a <;> simp [labelLeft, hl] at h ⊢
    exact h
  have right_tag {b : B} {i : Fin k} (h : labelRight (A := A) r b = .shared i) :
      r b = some i := by
    cases hr : r b <;> simp [labelRight, hr] at h ⊢
    exact h
  have lr {x y z} (hL : L x y) (hR : R y z) : ∃ i, y = Merged.shared i := by
    obtain ⟨_, a, _, _, ha⟩ := hL
    obtain ⟨b, _, _, hb, _⟩ := hR
    obtain ⟨i, hi⟩ := meeting_label (ha.trans hb.symm)
    exact ⟨i, ha.symm.trans hi⟩
  have rl {x y z} (hR : R x y) (hL : L y z) : ∃ i, y = Merged.shared i := by
    obtain ⟨a, _, _, ha, _⟩ := hL
    obtain ⟨_, b, _, _, hb⟩ := hR
    obtain ⟨i, hi⟩ := meeting_label (ha.trans hb.symm)
    exact ⟨i, ha.symm.trans hi⟩
  have oL {i j} : L (.shared i) (.shared j) → i < j := by
    rintro ⟨a, b, hab, hai, hbj⟩
    exact ol a b i j (left_tag hai) (left_tag hbj) hab
  have oR {i j} : R (.shared i) (.shared j) → i < j := by
    rintro ⟨a, b, hab, hai, hbj⟩
    exact orr a b i j (right_tag hai) (right_tag hbj) hab
  have hUnion := ordered_union_acyclic Merged.shared L R
    (lift_transitive (left_label_injective hl)) (lift_transitive (right_label_injective hr))
    (lift_irreflexive (left_label_injective hl) he) (lift_irreflexive (right_label_injective hr) hf)
    lr rl oL oR
  intro x h
  apply hUnion x
  refine Relation.TransGen.mono ?_ x x h
  rintro a b (⟨u, v, huv, hu, hv⟩ | ⟨u, v, huv, hu, hv⟩)
  · exact Or.inl ⟨u, v, Relation.TransGen.single huv, hu, hv⟩
  · exact Or.inr ⟨u, v, Relation.TransGen.single huv, hu, hv⟩

end ConsistencyGraphs
