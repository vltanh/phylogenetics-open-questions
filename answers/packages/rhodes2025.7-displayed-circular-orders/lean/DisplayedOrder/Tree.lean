import Mathlib

/-! Literal tagged binary trees, planar leaf words, and pruning.  Internal tags
are the vertices whose rotations are allowed to change.  No network-oracle
correctness assumption is hidden in these definitions. -/
namespace DisplayedOrder

inductive Tree (L V : Type)
  | leaf : L → Tree L V
  | node : V → Tree L V → Tree L V → Tree L V
  deriving DecidableEq

namespace Tree

variable {L K V : Type}

def leaves : Tree L V → List L
  | .leaf a => [a]
  | .node _ l r => leaves l ++ leaves r

def count : Tree L V → ℕ
  | .leaf _ => 1
  | .node _ l r => count l + count r

def word (b : V → Bool) : Tree L V → List L
  | .leaf a => [a]
  | .node v l r => if b v then word b r ++ word b l else word b l ++ word b r

def prune (f : L → Option K) : Tree L V → Option (Tree K V)
  | .leaf a => (f a).map Tree.leaf
  | .node v l r => match prune f l, prune f r with
    | none, none => none
    | some s, none => some s
    | none, some t => some t
    | some s, some t => some (.node v s t)

def optionWord (b : V → Bool) : Option (Tree L V) → List L
  | none => []
  | some t => word b t

theorem count_pos (t : Tree L V) : 0 < count t := by
  induction t with
  | leaf a => simp [count]
  | node v l r il ir => simp only [count]; omega

theorem leaves_length (t : Tree L V) : (leaves t).length = count t := by
  induction t <;> simp_all [leaves, count]

theorem false_word (t : Tree L V) : word (fun _ => false) t = leaves t := by
  induction t <;> simp_all [word, leaves]

theorem prune_word (f : L → Option K) (b : V → Bool) (t : Tree L V) :
    (word b t).filterMap f = optionWord b (prune f t) := by
  induction t with
  | leaf a => cases h : f a <;> simp [word, prune, optionWord, h]
  | node v l r il ir =>
      cases hb : b v <;> simp only [word, hb, Bool.false_eq_true,
        if_false, if_true, List.filterMap_append]
      all_goals rw [il, ir]
      all_goals cases hl : prune f l <;> cases hr : prune f r <;>
        simp [prune, optionWord, word, hl, hr, hb]

theorem complement_word (b : V → Bool) (t : Tree L V) :
    word (fun v => !(b v)) t = (word b t).reverse := by
  induction t with
  | leaf a => simp [word]
  | node v l r il ir =>
      cases hb : b v <;> simp [word, hb, il, ir, List.reverse_append]

theorem one_shape (t : Tree L V) (h : count t = 1) :
    ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | node v l r => have := count_pos l; have := count_pos r; simp only [count] at h; omega

theorem two_shape (t : Tree L V) (h : count t = 2) :
    ∃ v a b, t = .node v (.leaf a) (.leaf b) := by
  cases t with
  | leaf a => simp [count] at h
  | node v l r =>
      have hl := count_pos l; have hr := count_pos r
      simp only [count] at h
      obtain ⟨a, rfl⟩ := one_shape l (by omega)
      obtain ⟨b, rfl⟩ := one_shape r (by omega)
      exact ⟨v, a, b, rfl⟩

theorem three_shape (t : Tree L V) (h : count t = 3) :
    (∃ u v a b c, t = .node u (.node v (.leaf a) (.leaf b)) (.leaf c)) ∨
    (∃ u v a b c, t = .node u (.leaf a) (.node v (.leaf b) (.leaf c))) := by
  cases t with
  | leaf a => simp [count] at h
  | node u l r =>
      have hl := count_pos l; have hr := count_pos r
      simp only [count] at h
      by_cases hh : count l = 1
      · obtain ⟨a, rfl⟩ := one_shape l hh
        obtain ⟨v, b, c, rfl⟩ := two_shape r (by omega)
        exact Or.inr ⟨u, v, a, b, c, rfl⟩
      · obtain ⟨v, a, b, rfl⟩ := two_shape l (by omega)
        obtain ⟨c, rfl⟩ := one_shape r (by omega)
        exact Or.inl ⟨u, v, a, b, c, rfl⟩

def shape4 (k : Fin 5) (a b c d : L) (r s t : V) : Tree L V :=
  match k.val with
  | 0 => .node r (.node s (.node t (.leaf a) (.leaf b)) (.leaf c)) (.leaf d)
  | 1 => .node r (.node s (.leaf a) (.node t (.leaf b) (.leaf c))) (.leaf d)
  | 2 => .node r (.node s (.leaf a) (.leaf b)) (.node t (.leaf c) (.leaf d))
  | 3 => .node r (.leaf a) (.node s (.node t (.leaf b) (.leaf c)) (.leaf d))
  | _ => .node r (.leaf a) (.node s (.leaf b) (.node t (.leaf c) (.leaf d)))

theorem four_shape (z : Tree L V) (h : count z = 4) :
    ∃ (k : Fin 5) (a b c d : L) (r s t : V), z = shape4 k a b c d r s t := by
  cases z with
  | leaf a => simp [count] at h
  | node r l u =>
      have hl := count_pos l; have hu := count_pos u
      simp only [count] at h
      by_cases h1 : count l = 1
      · obtain ⟨a, rfl⟩ := one_shape l h1
        rcases three_shape u (by omega) with h3 | h3
        · obtain ⟨s, t, b, c, d, rfl⟩ := h3
          exact ⟨3, a, b, c, d, r, s, t, rfl⟩
        · obtain ⟨s, t, b, c, d, rfl⟩ := h3
          exact ⟨4, a, b, c, d, r, s, t, rfl⟩
      · by_cases h2 : count l = 2
        · obtain ⟨s, a, b, rfl⟩ := two_shape l h2
          obtain ⟨t, c, d, rfl⟩ := two_shape u (by omega)
          exact ⟨2, a, b, c, d, r, s, t, rfl⟩
        · obtain ⟨d, rfl⟩ := one_shape u (by omega)
          rcases three_shape l (by omega) with h3 | h3
          · obtain ⟨s, t, a, b, c, rfl⟩ := h3
            exact ⟨0, a, b, c, d, r, s, t, rfl⟩
          · obtain ⟨s, t, a, b, c, rfl⟩ := h3
            exact ⟨1, a, b, c, d, r, s, t, rfl⟩

end Tree
end DisplayedOrder

namespace DisplayedOrder.Tree
variable {L V : Type}

def vertices : Tree L V → List V
  | .leaf _ => []
  | .node v l r => v :: (vertices l ++ vertices r)

theorem word_length (b : V → Bool) (t : Tree L V) :
    (word b t).length = count t := by
  induction t with
  | leaf a => simp [word,count]
  | node v l r il ir => cases h : b v <;> simp [word,h,count,il,ir,Nat.add_comm]

theorem word_nonempty (b : V → Bool) (t : Tree L V) : word b t ≠ [] := by
  intro h
  have hp := count_pos t
  have hl := word_length b t
  rw [h] at hl
  simp only [List.length_nil] at hl
  omega

theorem word_perm (b : V → Bool) (t : Tree L V) : (word b t).Perm (leaves t) := by
  induction t with
  | leaf a => exact List.Perm.refl _
  | node v l r il ir =>
      cases h : b v
      · simpa [word,h,leaves] using il.append ir
      · have hh := (ir.append il).trans (List.perm_append_comm)
        simpa [word,h,leaves] using hh

/-- Elementary cancellation with a known prefix length. -/
theorem append_injective_length {a b c d : List L} (hl : a.length = c.length)
    (he : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
      have hc : c = [] := by simpa using hl.symm
      subst c
      exact ⟨rfl,by simpa using he⟩
  | cons x xs ih =>
      cases c with
      | nil => simp at hl
      | cons y ys =>
          have hxy : x = y := List.cons.inj he |>.1
          have htail : xs ++ b = ys ++ d := List.cons.inj he |>.2
          obtain ⟨rfl,hbd⟩ := ih (by simpa using hl) htail
          exact ⟨by simp [hxy],hbd⟩

theorem disjoint_append_ne (l r : Tree L V) (f g : V → Bool)
    (hd : (leaves l).Disjoint (leaves r)) :
    word f l ++ word f r ≠ word g r ++ word g l := by
  intro he
  cases hl : word f l with
  | nil => exact word_nonempty f l hl
  | cons a as =>
      cases hr : word g r with
      | nil => exact word_nonempty g r hr
      | cons b bs =>
          have hab : a = b := by simpa [hl,hr] using congrArg List.head? he
          have ha : a ∈ leaves l := (word_perm f l).mem_iff.mp (by simp [hl])
          have hb : b ∈ leaves r := (word_perm g r).mem_iff.mp (by simp [hr])
          subst b
          exact List.disjoint_left.mp hd ha hb

/-- A planar leaf word determines every rotation at a tagged internal vertex.
In particular, when the internal tags cover V, distinct assignments give
 distinct linear orders. -/
theorem word_eq_iff (t : Tree L V) (hn : (leaves t).Nodup) (f g : V → Bool) :
    word f t = word g t ↔ ∀ v ∈ vertices t, f v = g v := by
  revert hn f g
  induction t with
  | leaf a => intro hn f g; simp [word,vertices]
  | node v l r il ir =>
      intro hn f g
      have hd : (leaves l).Nodup ∧ (leaves r).Nodup ∧ (leaves l).Disjoint (leaves r) :=
        ⟨List.Nodup.of_append_left hn, List.Nodup.of_append_right hn, List.disjoint_of_nodup_append hn⟩
      have il' := il hd.1 f g
      have ir' := ir hd.2.1 f g
      constructor
      · intro he
        have hv : f v = g v := by
          cases hf : f v <;> cases hg : g v
          · rfl
          · exact False.elim (disjoint_append_ne l r f g hd.2.2 (by simpa [word,hf,hg] using he))
          · exact False.elim (disjoint_append_ne l r g f hd.2.2 (by simpa [word,hf,hg] using he.symm))
          · rfl
        have hp : word f l = word g l ∧ word f r = word g r := by
          cases hf : f v
          · have hg : g v = false := hv.symm.trans hf
            exact append_injective_length (by simp [word_length]) (by simpa [word,hf,hg] using he)
          · have hg : g v = true := hv.symm.trans hf
            have hh := append_injective_length (a:=word f r) (b:=word f l)
              (c:=word g r) (d:=word g l) (by simp [word_length]) (by simpa [word,hf,hg] using he)
            exact ⟨hh.2,hh.1⟩
        intro w hw
        simp only [vertices,List.mem_cons,List.mem_append] at hw
        rcases hw with rfl | hw | hw
        · exact hv
        · exact il'.mp hp.1 w hw
        · exact ir'.mp hp.2 w hw
      · intro h
        have hv := h v (by simp [vertices])
        have hl := il'.mpr (fun w hw => h w (by simp [vertices,hw]))
        have hr := ir'.mpr (fun w hw => h w (by simp [vertices,hw]))
        simp only [word]
        rw [hv,hl,hr]

end DisplayedOrder.Tree
