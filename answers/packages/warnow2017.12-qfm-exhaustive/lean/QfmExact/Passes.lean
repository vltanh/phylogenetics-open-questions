module

public import QfmExact.Defs

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

variable {L : Side} {moves : List ℕ} {x : ℕ} {z : ℤ} {k : ℕ}

def Trail (i : Input) (A L : Side) (moves : List ℕ) : Prop :=
  (∀ j, ∀ hj : j < moves.length,
    Best i (after A (moves.take j)) ((moves.take j).toFinset ∪ L) moves[j]) ∧
  ∀ x, ¬ Eligible i (after A moves) (moves.toFinset ∪ L) x

theorem pass_iff : Pass i A moves ↔ Feasible i A ∧ Trail i A ∅ moves := by
  simp only [Trail,Pass,Best,union_empty]

theorem trail_cons : Trail i A L (x::moves) ↔
    Best i A L x ∧ Trail i (flip A x) (insert x L) moves := by
  unfold Trail
  simp only [List.length_cons,List.toFinset_cons,insert_union,
    after,List.foldl_cons]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨by simpa using h 0 (by omega),⟨?_,by simpa [union_insert] using k⟩⟩
    intro j hj
    have hh := h (j+1) (by omega)
    rw [List.getElem_cons_succ] at hh
    simpa [union_insert,insert_union] using hh
  · rintro ⟨h,m,k⟩
    refine ⟨?_,by simpa [union_insert] using k⟩
    rintro (_|j) hj
    · simpa using h
    simpa [union_insert,insert_union] using m j (by omega)

theorem trail_nil : Trail i A L [] ↔ ∀ x, ¬ Eligible i A L x := by
  simp [Trail,after]

theorem prefix_cons : IsPrefixCut A (x::moves) B ↔ B = A ∨
    IsPrefixCut (flip A x) moves B := by
  unfold IsPrefixCut
  constructor
  · rintro ⟨(_|j),hj,e⟩
    · exact .inl e
    exact .inr ⟨j,Nat.le_of_succ_le_succ hj,e⟩
  · rintro (e|⟨j,hj,e⟩)
    · exact ⟨0,Nat.zero_le _,e⟩
    · exact ⟨j+1,Nat.succ_le_succ hj,e⟩

theorem initial_cut (A : Side) (moves : List ℕ) : IsPrefixCut A moves A := ⟨0,by simp,rfl⟩

theorem move_decreases (e : Eligible i A L x) :
    (i.taxa \ insert x L).card < (i.taxa \ L).card := by
  apply card_lt_card
  refine ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _),fun k => ?_⟩
  exact (mem_sdiff.mp (k e.1)).2 (mem_insert_self _ _)

private theorem choice (h : ∃ x, Eligible i A L x) : ∃ x, Best i A L x := by
  classical
  let S := i.taxa.filter (Eligible i A L)
  obtain ⟨u,hu⟩ := h
  have hh : S.Nonempty := ⟨u,mem_filter.mpr ⟨(mem_sdiff.mp hu.1).1,hu⟩⟩
  obtain ⟨v,hv,hs⟩ := exists_max_image S (fun x => i.score (flip A x)) hh
  let F := S.filter (fun x => i.score (flip A x) = i.score (flip A v))
  obtain ⟨w,hw,ht⟩ := exists_max_image F (fun x => i.satisfied (flip A x))
    ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hw
  refine ⟨w,(mem_filter.mp h1).2,?_⟩
  intro y hy
  have ys : y ∈ S := mem_filter.mpr ⟨(mem_sdiff.mp hy.1).1,hy⟩
  unfold RankLE
  rw [h2]
  rcases (hs y ys).lt_or_eq with l|e
  · exact .inl l
  exact .inr ⟨e,ht y (mem_filter.mpr ⟨ys,e⟩)⟩

theorem trail_exists (i : Input) (A L : Side) : ∃ moves, Trail i A L moves := by
  suffices ∀ k, (i.taxa \ L).card ≤ k → ∃ moves, Trail i A L moves by
    exact this _ le_rfl
  intro k
  induction k generalizing A L with
  | zero =>
    intro h
    exact ⟨[], trail_nil.mpr (fun x e => by have := move_decreases e; omega)⟩
  | succ k ih =>
    intro h
    by_cases m : ∃ x, Eligible i A L x
    · obtain ⟨x,b⟩ := choice m
      obtain ⟨ms,p⟩ := ih (flip A x) (insert x L) (by have := move_decreases b.1; omega)
      exact ⟨x::ms,trail_cons.mpr ⟨b,p⟩⟩
    exact ⟨[],trail_nil.mpr (not_exists.mp m)⟩

theorem screen_iff (hz : i.score A ≤ z) (hb : (i.taxa \ L).card ≤ k) :
    Screen i z A L k ↔ ∀ ms, Trail i A L ms →
      ∃ C, IsPrefixCut A ms C ∧ z < i.score C := by
  induction k generalizing A L with
  | zero =>
    rw [Screen]
    refine ⟨False.elim,fun h => ?_⟩
    obtain ⟨C,⟨j,hj,e⟩,lt⟩ := h [] (trail_nil.mpr (fun x e => by
      have := move_decreases e; omega))
    simp [after] at e
    exact lt.not_ge (e.symm ▸ hz)
  | succ k ih =>
    rw [Screen]
    constructor
    · rintro ⟨⟨x,hx⟩,h⟩ (_|⟨y,ms⟩) tr
      · exact False.elim ((trail_nil.mp tr) x hx)
      obtain ⟨b,p⟩ := trail_cons.mp tr
      rcases h y b with lt|screen
      · exact ⟨_,prefix_cons.mpr (.inr (initial_cut _ _)),lt⟩
      by_cases l : i.score (flip A y) ≤ z
      · obtain ⟨C,pf,hc⟩ := (ih l (by have := move_decreases b.1; omega)).mp screen ms p
        exact ⟨C,prefix_cons.mpr (.inr pf),hc⟩
      · exact ⟨_,prefix_cons.mpr (.inr (initial_cut _ _)),lt_of_not_ge l⟩
    intro h
    constructor
    · by_contra no
      obtain ⟨C,⟨j,hj,e⟩,lt⟩ := h [] (trail_nil.mpr (not_exists.mp no))
      simp [after] at e
      exact lt.not_ge (e.symm ▸ hz)
    intro y b
    rcases lt_or_ge z (i.score (flip A y)) with l|l
    · exact .inl l
    right
    refine (ih l (by have := move_decreases b.1; omega)).mpr ?_
    intro ms p
    obtain ⟨C,pf,hc⟩ := h (y::ms) (trail_cons.mpr ⟨b,p⟩)
    rcases prefix_cons.mp pf with e|e
    · exact False.elim (hc.not_ge (e.symm ▸ hz))
    exact ⟨C,e,hc⟩

theorem pass_screen_iff (i : Input) (A : Side) (feasible : Feasible i A) :
    Screen i (i.score A) A ∅ i.taxa.card ↔ ∀ moves, Pass i A moves →
      ∃ C, IsPrefixCut A moves C ∧ i.score A < i.score C := by
  rw [screen_iff le_rfl (by simp)]
  simp [pass_iff,feasible]

end QfmExact
