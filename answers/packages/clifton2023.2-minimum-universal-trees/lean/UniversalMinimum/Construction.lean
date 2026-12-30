module

public import UniversalMinimum.Basic

@[expose] public section

namespace UniversalMinimum

theorem each_slot_pos {n x : ℕ} (h : x ∈ slots n) : 0 < x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; simp [slots_zero] at h
    rw [slots_pos (by omega)] at h
    rcases List.mem_append.mp h with h | h
    · exact ih (n/2) (by omega) h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact ih (n/2) (by omega) h

theorem split_after {xs : List ℕ} {b : ℕ} (h : b < xs.sum) :
    ∃ pre x post, xs = pre ++ x :: post ∧ pre.sum ≤ b ∧ b < pre.sum + x := by
  induction xs generalizing b with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : b < a
    · exact ⟨[], a, xs, rfl, by simp, by simpa using ha⟩
    have rem : b-a < xs.sum := by simp [List.sum_cons] at h; omega
    obtain ⟨pre,x,post,eq,small,large⟩ := ih rem
    exact ⟨a::pre,x,post,by simp [eq],by simp; omega,by simp; omega⟩

theorem slots_dominate (n : ℕ) (xs : List ℕ) (pos : ∀ m ∈ xs, 0 < m)
    (budget : xs.sum ≤ n) : Dominates (· ≤ ·) xs (slots n) := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => exact .nil _
    | cons a as =>
      have npos : 0 < n := by have := pos a (by simp); simp at budget; omega
      rw [slots_pos npos]
      by_cases allBefore : (a::as).sum ≤ n/2
      · simpa using (ih (n/2) (by omega) (a::as) pos allBefore).append (.nil (n::slots (n/2)))
      · obtain ⟨pre,x,post,eq,hpre,hcross⟩ := split_after (by omega : n/2 < (a::as).sum)
        rw [eq] at pos budget ⊢
        rw [List.sum_append,List.sum_cons] at budget
        have hpost : post.sum ≤ n/2 := by omega
        have one := ih (n/2) (by omega) pre (fun m mem => pos m (List.mem_append_left _ mem)) hpre
        have two := ih (n/2) (by omega) post
          (fun m mem => pos m (List.mem_append_right _ (List.mem_cons_of_mem _ mem))) hpost
        exact one.append (.take (by omega : x ≤ n) two)

theorem Dominates.map_of {α β γ δ : Type*} {r : α → β → Prop} {s : γ → δ → Prop}
    {xs : List α} {ys : List β} (f : α → γ) (g : β → δ) (h : Dominates r xs ys)
    (congr : ∀ x ∈ xs, ∀ y ∈ ys, r x y → s (f x) (g y)) :
    Dominates s (xs.map f) (ys.map g) := by
  induction h with
  | nil _ => exact .nil _
  | skip _ ih =>
    exact .skip (ih fun x hx y hy => congr x hx y (List.mem_cons_of_mem _ hy))
  | take h _ ih =>
    exact .take (congr _ (by simp) _ (by simp) h)
      (ih fun x hx y hy => congr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) )

theorem dominates_trees {n : ℕ} (T : ℕ → Tree) (xs : List Tree) (budget : (xs.map leaves).sum ≤ n)
    (univ : ∀ k ∈ slots n, UniversalUpTo k (T k)) :
    Dominates Emb xs ((slots n).map T) := by
  have d := slots_dominate n (xs.map leaves) (by
    simp only [List.mem_map]; rintro m ⟨t,_,rfl⟩; exact leaves_pos t) budget
  clear budget
  generalize hs : slots n = ys at d univ ⊢
  clear hs
  generalize hx : xs.map leaves = bs at d
  induction d generalizing xs with
  | nil ys =>
    obtain rfl : xs = [] := List.map_eq_nil_iff.mp hx
    exact .nil _
  | skip _ ih =>
    exact .skip (ih xs (fun k h => univ k (List.mem_cons_of_mem _ h)) hx)
  | @take weight weights cap caps h _ ih =>
    cases xs with
    | nil => simp at hx
    | cons tree trees =>
      simp only [List.map_cons,List.cons.injEq] at hx
      exact .take (univ cap (by simp) tree (hx.1.symm ▸ h))
        (ih trees (fun k ha => univ k (List.mem_cons_of_mem _ ha)) hx.2)

/-- Cut an input tree just above the first vertex whose two daughters are below
the threshold. The remaining two daughters may be exchanged. -/
theorem threshold_cut (r : ℕ) (hr : 2 ≤ r) (T : Tree) (big : r ≤ leaves T) :
    ∃ (side : List Tree) (A B : Tree),
      leaves B ≤ leaves A ∧ leaves A < r ∧ r ≤ leaves A + leaves B ∧
      (side.map leaves).sum + (leaves A + leaves B) = leaves T ∧
      Emb T (graft side (.node A B)) := by
  induction T with
  | leaf => simp only [leaves] at big; omega
  | node X Y ihX ihY =>
    by_cases hx : r ≤ leaves X
    · obtain ⟨side,A,B,order,cap,rest,sz,emb⟩ := ihX hx
      exact ⟨Y::side,A,B,order,cap,rest,by simp only [leaves,List.map_cons,List.sum_cons] at *; omega,
        .flip (.refl Y) emb⟩
    by_cases hy : r ≤ leaves Y
    · obtain ⟨side,A,B,order,cap,rest,sz,emb⟩ := ihY hy
      exact ⟨X::side,A,B,order,cap,rest,by simp only [leaves,List.map_cons,List.sum_cons] at *; omega,
        .branch (.refl X) emb⟩
    by_cases h : leaves Y ≤ leaves X
    · exact ⟨[], X,Y,h,by omega,big,by simp [leaves],.refl _⟩
    · exact ⟨[], Y,X,by omega,by omega,by simpa [leaves, Nat.add_comm] using big,
        by simp [leaves,Nat.add_comm],.flip (.refl Y) (.refl X)⟩

/-- A capacity template for any choice of the threshold, with the input order n. -/
def template (F : ℕ → Tree) (n r : ℕ) : Tree :=
  graft ((slots (n-r)).map F) (.node (F (r-1)) (F (n/2)))

theorem template_universal (F : ℕ → Tree) (n r : ℕ)
    (range : 2 ≤ r ∧ r ≤ n)
    (slots_univ : ∀ k ∈ slots (n-r), UniversalUpTo k (F k))
    (large : UniversalUpTo (r-1) (F (r-1))) (small : UniversalUpTo (n/2) (F (n/2))) :
    Universal n (template F n r) := by
  intro S hs
  obtain ⟨xs,A,B,order,cap,rest,sz,emb⟩ := threshold_cut r range.1 S (by omega)
  have db : (xs.map leaves).sum ≤ n-r := by omega
  have fixed : Emb (.node A B) (.node (F (r-1)) (F (n/2))) :=
    .branch (large A (by omega)) (small B (by omega))
  exact emb.trans ((dominates_trees F xs db slots_univ).graft fixed)

theorem host_step (threshold : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    host threshold n = template (host threshold) n (split threshold n) := by
  rw [host]
  simp only [dite_eq_left hn,template]
  congr 1
  exact List.attach_map_val

theorem host_universal (threshold : ℕ → ℕ) (n : ℕ) :
    Universal n (host threshold n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [host_step threshold hn]
      have range := split_bounds threshold hn
      apply template_universal _ _ _ range
      · intro k hk
        apply (universal_iff_up_to _ _).mp
        exact ih k (lt_of_le_of_lt (each_slot_le hk) (by omega))
      · exact (universal_iff_up_to _ _).mp (ih _ (by omega))
      · exact (universal_iff_up_to _ _).mp (ih _ (by omega))
    · rw [host]
      simp only [dite_eq_right hn, Universal]
      intro S hs
      cases S with
      | leaf => exact .leaf _
      | node a b =>
        have p := leaves_pos a
        have q := leaves_pos b
        simp only [leaves] at hs
        omega

theorem host_recurrence (threshold : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    leaves (host threshold n) =
      ((slots (n - split threshold n)).map (leaves ∘ host threshold)).sum +
      (leaves (host threshold (split threshold n - 1)) + leaves (host threshold (n/2))) := by
  rw [host_step threshold hn, template, graft_size]
  simp only [List.map_map,leaves]

end UniversalMinimum
