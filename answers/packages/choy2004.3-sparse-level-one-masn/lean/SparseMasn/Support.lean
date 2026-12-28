module

public import SparseMasn.Recursion

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


def Tree.Has (i : Fin n) : Tree n → Prop
  | .empty => False
  | .leaf a => a = i
  | .join a b => a.Has i ∨ b.Has i

theorem Tree.has_of_pos (p : 0 < T.leafCount) : ∃ i, T.Has i := by
  induction T with
  | empty => simp [leafCount] at p
  | leaf i => exact ⟨i,rfl⟩
  | join a b ih jh =>
    rw [leafCount] at p
    by_cases z : 0 < a.leafCount
    · obtain ⟨i,h⟩ := ih z
      exact ⟨i,.inl h⟩
    · obtain ⟨i,h⟩ := jh (by omega)
      exact ⟨i,.inr h⟩

theorem Accepts.positive (h : Accepts G u T) (ne : T ≠ .empty) : 0 < T.leafCount := by
  induction h with
  | empty => contradiction
  | literal => exact Nat.one_pos
  | descend _ _ ih => exact ih ne
  | join _ k _ _ _ ih _ | swapped _ k _ _ _ ih _ =>
    exact Nat.add_pos_left (ih k) _

theorem Grammar.ReachesLabel.lift (e : G.Edge u a) (k : G.ReachesLabel a i) :
    G.ReachesLabel u i := by
  obtain ⟨x,w,l⟩ := k
  exact ⟨x,(Reaches.edge e).trans w,l⟩

theorem Grammar.ReachesLabel.accepts (r : G.ReachesLabel u i) : Accepts G u (.leaf i) := by
  obtain ⟨_,p,h⟩ := r
  exact (Accepts.literal h).lift p

theorem Accepts.has (cg : Closed G) (t : Accepts G u T) (k : T.Has i) :
    G.ReachesLabel u i := by
  induction t with
  | empty => contradiction
  | literal e =>
    rw [Tree.Has] at k
    exact ⟨_,.refl _,k ▸ e⟩
  | descend e _ ih => exact (ih k).lift e
  | join f _ _ _ _ ih jh =>
    have e := cg (.inl f)
    exact k.elim (fun t => (ih t).lift e.1) (fun t => (jh t).lift e.2)
  | swapped f _ _ _ _ ih jh =>
    have e := cg (.inl f)
    exact k.elim (fun t => (ih t).lift e.2) (fun t => (jh t).lift e.1)

theorem Best.positive {s} (h : Best G H s) (cg : Closed G) (ch : Closed H) :
    0 < s u z ↔ CommonLabel G H u z := by
  constructor
  · intro p
    obtain ⟨_,⟨t,r,_⟩,e⟩ := h u z
    rw [e] at p
    obtain ⟨i,k⟩ := Tree.has_of_pos p
    exact ⟨i,t.has cg k,r.has ch k⟩
  · rintro ⟨_,a,b⟩
    exact h.le a.accepts b.accepts

theorem Network.Trace.has {p x A} (t : N.Trace p x T A) (k : T.Has i) :
    ∃ y ∈ A, N.label y = some i := by
  induction t with
  | empty => contradiction
  | leaf e =>
    rw [Tree.Has] at k
    exact ⟨_,by simp,k ▸ e⟩
  | step _ _ _ ih =>
    obtain ⟨y,h,l⟩ := ih k
    exact ⟨y,.inr h,l⟩
  | fork _ _ _ _ _ _ _ ih jh =>
    rcases k with k|k
    · obtain ⟨y,h,l⟩ := ih k
      exact ⟨y,.inr (.inl h),l⟩
    · obtain ⟨y,h,l⟩ := jh k
      exact ⟨y,.inr (.inr h),l⟩

theorem Grammar.Represents.display (r : G.Represents N) (h : Accepts G u T)
    (k : T ≠ .empty) : ∃ τ, N.Displays u.1 τ T := by
  rcases u with ⟨x,_|_⟩
  · exact ⟨_,(r.1 x _).mp h⟩
  · by_cases t : ∃ g, N.ArmTarget x g
    · obtain ⟨g,p⟩ := t
      exact ⟨_,(r.2.1 x g p _).mp h⟩
    · exact (k ((r.2.2.1 x t _).mp h)).elim

theorem reach_vertex (d : N.Valid) (r : G.Represents N) (p : G.ReachesLabel u i)
    {y} (hy : N.label y = some i) : N.Below u.1 y := by
  obtain ⟨_,t⟩ := r.display p.accepts (by simp)
  obtain ⟨_,_,_,tr,_⟩ := t.found d
  obtain ⟨x,h,l⟩ := tr.has (i := i) rfl
  exact (Network.unique_label d i).unique l hy ▸ tr.reaches h

def reaching (G : Grammar n v) (i : Fin n) : Finset (State v) :=
  univ.filter (fun x => G.ReachesLabel x i)

theorem reaching_bound (d : N.Valid) (lev : N.BlockLevelOne) (r : G.Represents N)
    {b : ℕ} (k : N.HeightAtMost b) (i : Fin n) : #(reaching G i) ≤ 4 * (b + 1) := by
  obtain ⟨x,l,_⟩ := Network.unique_label d i
  have su : reaching G i ⊆ N.ancestors x ×ˢ (univ : Finset Bool) :=
    fun y hy => mem_product.mpr
      ⟨Network.mem_anc.mpr (reach_vertex d r (mem_filter.mp hy).2 l),mem_univ _⟩
  have c := card_le_card su
  simp only [card_product,card_univ,Fintype.card_bool] at c
  have z := Network.depth_bound d lev x k
  omega

theorem support_bound (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (ng : G.Represents N) (mh : H.Represents M) {k l} (p : N.HeightAtMost k)
    (q : M.HeightAtMost l) : supportSize G H ≤ 16 * n * (k + 1) * (l + 1) := by
  let f := fun i => reaching G i ×ˢ reaching H i
  have su : univ.filter (fun x : State v × State w => CommonLabel G H x.1 x.2) ⊆
      univ.biUnion f := by
    intro x hx
    obtain ⟨i,p,q⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i, mem_univ _,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,p⟩,mem_filter.mpr ⟨mem_univ _,q⟩⟩⟩
  apply le_trans (le_trans (card_le_card su) card_biUnion_le)
  calc
    _ ≤ ∑ _ : Fin n, (4 * (k + 1) * (4 * (l + 1))) := by
      apply sum_le_sum
      intro i _
      unfold f;rw [card_product]
      exact Nat.mul_le_mul (reaching_bound vn ln ng p i) (reaching_bound vm lm mh q i)
    _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm ]

end SparseMasn
