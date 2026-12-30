module

public import SparseMasn.Switch

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}

variable {p p' : Fin v → Fin v} {A B : Set (Fin v)} {T U : Tree n}
    {k : Finset (Fin n)} {i j : Fin n} {z : Fin v} {τ : Option (Fin v)}


def Matches (N : Network n v) (p : Fin v → Fin v) (k : Finset (Fin n))
    (x : Fin v) (A : Set (Fin v)) : Prop :=
  ∀ y, N.Sees p x y → ∀ i, N.label y = some i → (i ∈ k ↔ y ∈ A)

theorem exact_labels (d : N.Valid) (p : Fin v → Fin v) (x : Fin v) (A : Set (Fin v)) :
    ∃ k, N.Matches p k x A := by
  refine ⟨univ.filter (fun i => ∃ z ∈ A, N.label z = some i),?_⟩
  intro y _ i hy
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨z,hz,ez⟩ => (unique_label d i).unique ez hy ▸ hz, fun h => ⟨y,h,hy⟩⟩

theorem Matches.step (d : N.Valid) (m : N.Matches p k x (insert x A))
    (ea : N.Selected p x a) : N.Matches p k a A := by
  intro y z i l
  have ne : y ≠ x := fun t => no_back d ea.1 (t ▸ seen_below z)
  rw [m _ ((Reaches.edge ea).trans z) i l,Set.mem_insert_iff,or_iff_right ne]

theorem Matches.fork (d : N.Valid) (m : N.Matches p k x (insert x (A ∪ B)))
    (ea : N.Selected p x a) (eb : N.Selected p x b) (ne : a ≠ b)
    (tb : N.Trace p b U B) : N.Matches p k a A := by
  intro y z i l
  rw [m.step d ea _ z i l,Set.mem_union,or_iff_left]
  exact fun h => ne (seen_unique d ea eb z (tb.sees h))

variable {r : ℕ}

theorem Branch.absent (d : N.Valid) (m : N.Matches p k x (insert x A))
    (ea : N.Selected p x a) (ta : N.Trace p a T A) (eb : N.Edge x b) (ne : a ≠ b) :
    N.Branch p k τ r x b = .empty := by
  unfold Branch
  split
  · rename_i hb
    have sel : N.Selected p x b := ⟨eb,hb⟩
    apply switched_none d
    intro y z i l hy
    exact ne (seen_unique d ea sel (ta.sees ((m.step d sel _ z i l).mp hy)) z)
  · rfl

theorem single_step (d : N.Valid) (m : N.Matches p k x (insert x A))
    (ea : N.Selected p x a) (ta : N.Trace p a T A) (allow : some x ≠ τ) :
    N.switched p k τ (r+1) x = N.switched p k τ r a := by
  have e := ea.1
  have h : N.Branch p k τ r x a = N.switched p k τ r a := by simp [Branch,ea.2]
  rcases children_cases d x with ch|⟨b,ch⟩|⟨b,c,ch,ne⟩
  · simp [Edge,ch] at e
  · simp [Edge,ch] at e
    subst b
    rw [sw_one d ch allow,h]
  · simp [Edge,ch] at e
    rw [sw_two d ch allow]
    rcases e with rfl|rfl
    · rw [Branch.absent d m ea ta (show N.Edge x c by simp [Edge,ch]) ne,h,Tree.empty_right]
    · rw [Branch.absent d m ea ta (show N.Edge x b by simp [Edge,ch]) (Ne.symm ne),h,
        Tree.empty_left]

theorem Trace.restore (d : N.Valid) (tr : N.Trace p x T A) (m : N.Matches p k x A)
    (t : Avoids τ A) (size : #(N.descendants x) ≤ r) :
    SameTree T (N.switched p k τ r x) := by
  have pos : ∀ a, 0 < #(N.descendants a) :=
    fun a => card_pos.mpr ⟨a,mem_desc.mpr (.refl _)⟩
  induction tr generalizing r with
  | empty =>
    rw [switched_none d (fun y z i l h => (m _ z i l).mp h)]
    exact .empty
  | @leaf x i e =>
    cases r with
    | zero => exact ((pos x).not_ge size).elim
    | succ r =>
      rw [sw_leaf e (t x (by simp)),ite_eq_left ((m _ (.refl _) i e).mpr (by simp))]
      exact .leaf i
  | @step x a T A e _ ta ih =>
    cases r with
    | zero => exact ((pos x).not_ge size).elim
    | succ r =>
      rw [single_step d m e ta (t x (.inl rfl))]
      exact ih (m.step d e) (fun _ hy => t _ (.inr hy))
        (Nat.le_of_lt_succ (lt_of_lt_of_le (down d e.1) size))
  | @fork x a b T U A B e f ne nt nu ta tb ih jh =>
    cases r with
    | zero => exact ((pos x).not_ge size).elim
    | succ r =>
      have sa := ih (m.fork d e f ne tb) (fun _ hy => t _ (.inr (.inl hy)))
        (r := r) (Nat.le_of_lt_succ (lt_of_lt_of_le (down d e.1) size))
      have sb := jh ((show N.Matches p k x (insert x (B ∪ A)) by
          rw [Set.union_comm]; exact m).fork d f e (Ne.symm ne) ta)
        (fun _ hy => t _ (.inr (.inr hy))) (r := r)
        (Nat.le_of_lt_succ (lt_of_lt_of_le (down d f.1) size))
      have ox := t x (.inl rfl)
      rcases children_eq d e.1 f.1 ne with order|order
      · rw [sw_two d order ox]
        simp only [Branch,ite_eq_left e.2,ite_eq_left f.2,
          Tree.combine_of_ne (sa.nonempty nt) (sb.nonempty nu)]
        exact .join sa sb
      · rw [sw_two d order ox]
        simp only [Branch,ite_eq_left e.2,ite_eq_left f.2,
          Tree.combine_of_ne (sb.nonempty nu) (sa.nonempty nt)]
        exact .swapped sa sb

theorem Trace.displays (d : N.Valid) (tr : N.Trace p x T A) (ch : N.Choice p)
    (t : Avoids τ A) : N.Displays x τ T := by
  obtain ⟨k,m⟩ := exact_labels d p x A
  exact ⟨p,ch,k,tr.restore d m t (by simpa using card_le_univ (N.descendants x))⟩

theorem display_trace (d : N.Valid) : N.Displays x τ T ↔ ∃ p,
    N.Choice p ∧ ∃ A, N.Trace p x T A ∧ Avoids τ A :=
  ⟨Displays.found d,fun ⟨_,ch,_,tr,avoid⟩ => tr.displays d ch avoid⟩

end Network

end SparseMasn
