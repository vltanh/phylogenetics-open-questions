import ClonalMDMT.Planning

namespace ClonalMDMT

/-- Realize a marked clone inside a genuine species tree, using only its
root-to-a path. The inequality allows harmless overcounting at marked nodes
whose two children happen to be leaves. -/
theorem clone_build {S : Species α} {a : α} {H : ℕ}
    (ha : LeafAt S (branch H) a) {T : Shape} (P : Plan T) (d : ℕ)
    (hh : d + P.height ≤ H) :
    ∃ r, ∃ M : Placement S (clone a T) r,
      Prefix (branch d) r ∧ M.cost ≤ P.cost := by
  induction P generalizing d with
  | leaf =>
      refine ⟨branch H, .leaf ha, branch_prefix ?_, ?_⟩
      · simpa [Plan.height] using hh
      · exact Nat.le_refl 0
  | @dup w L R pl pr ihL ihR =>
      have hL : d + pl.height ≤ H := by
        have := le_max_left pl.height pr.height
        simp only [Plan.height] at hh
        omega
      have hR : d + pr.height ≤ H := by
        have := le_max_right pl.height pr.height
        simp only [Plan.height] at hh
        omega
      obtain ⟨q, l, hl, hcL⟩ := ihL d hL
      obtain ⟨r, rr, hr, hcR⟩ := ihR d hR
      refine ⟨branch d, .fork hl hr l rr, prefix_refl _, ?_⟩
      change l.cost + rr.cost + (if branch d = q ∨ branch d = r then w else 0) ≤
        w + pl.cost + pr.cost
      split_ifs <;> omega
  | @split w L R pl pr ihL ihR =>
      have hL : d + 1 + pl.height ≤ H := by
        have := le_max_left pl.height pr.height
        simp only [Plan.height] at hh
        omega
      have hR : d + 1 + pr.height ≤ H := by
        have := le_max_right pl.height pr.height
        simp only [Plan.height] at hh
        omega
      obtain ⟨q, l, hl, hcL⟩ := ihL (d + 1) hL
      obtain ⟨r, rr, hr, hcR⟩ := ihR (d + 1) hR
      have hb : Prefix (branch d) (branch (d + 1)) := branch_prefix (by omega)
      have hq := prefix_length hl
      have hr' := prefix_length hr
      have hd : ¬(branch d = q ∨ branch d = r) := by
        simp only [branch_length] at hq hr'
        intro he
        rcases he with he | he
        · have := congrArg List.length he
          simp only [branch_length] at this
          omega
        · have := congrArg List.length he
          simp only [branch_length] at this
          omega
      refine ⟨branch d, .fork (prefix_trans hb hl) (prefix_trans hb hr) l rr,
        prefix_refl _, ?_⟩
      change l.cost + rr.cost + (if branch d = q ∨ branch d = r then w else 0) ≤
        pl.cost + pr.cost
      rw [if_neg hd]
      omega

def SideLeaves (S : Species α) (j : ℕ) : List α → Prop
  | [] => True
  | b :: rest => LeafAt S (branch j ++ [false]) b ∧ SideLeaves S (j + 1) rest

theorem side_lift {L R : Species α} {bs : List α} {j : ℕ}
    (h : SideLeaves R j bs) : SideLeaves (.fork L R) (j + 1) bs := by
  induction bs generalizing j with
  | nil => trivial
  | cons b bs ih =>
      refine ⟨?_, ih h.2⟩
      simpa [branch, List.replicate_succ, List.cons_append] using LeafAt.right h.1

theorem caterpillar_sides (bs : List α) (a : α) :
    SideLeaves (caterpillar bs a) 0 bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
      refine ⟨?_, side_lift ih⟩
      change LeafAt (.fork (.leaf b) (caterpillar bs a)) [false] b
      exact .left (.here b)

theorem caterpillar_anchor (bs : List α) (a : α) :
    LeafAt (caterpillar bs a) (branch bs.length) a := by
  induction bs with
  | nil => exact .here a
  | cons b bs ih =>
      simpa [caterpillar, branch, List.replicate_succ] using LeafAt.right ih

/-- Explicit construction: spend the first k spine nodes as duplications,
then descend once at each remaining spine node. Every image is a node path
in the canonical caterpillar, not an abstract recurrence state. -/
theorem pad_build {S : Species α} {a : α} {H : ℕ}
    (ha : LeafAt S (branch H) a) (bs : List α) {T : Shape} (P : Plan T)
    (j d k : ℕ) (hside : SideLeaves S j bs) (hdj : d ≤ j)
    (hk : k ≤ bs.length) (hh : d + (bs.length - k) + P.height ≤ H) :
    ∃ r, ∃ M : Placement S (pad bs (clone a T)) r,
      Prefix (branch d) r ∧ M.cost ≤ k + P.cost := by
  induction bs generalizing j d k with
  | nil =>
      have he : k = 0 := by simpa using hk
      subst k
      obtain ⟨r, M, hr, hc⟩ := clone_build ha P d (by simpa using hh)
      refine ⟨r, M, hr, ?_⟩
      change M.cost ≤ 0 + P.cost
      rw [Nat.zero_add]
      exact hc
  | cons b bs ih =>
      have hl := side_prefix hdj
      cases k with
      | zero =>
          have hb : d + 1 + (bs.length - 0) + P.height ≤ H := by
            simp only [List.length_cons, Nat.sub_zero] at hh
            omega
          obtain ⟨r, rr, hr, hc⟩ := ih (j + 1) (d + 1) 0 hside.2 (by omega)
            (Nat.zero_le _) hb
          have hbr : Prefix (branch d) r :=
            prefix_trans (branch_prefix (by omega)) hr
          have hrl := prefix_length hr
          have hdup : ¬(branch d = branch j ++ [false] ∨ branch d = r) := by
            simp only [branch_length] at hrl
            intro he
            rcases he with he | he
            · have he' := congrArg List.length he
              simp only [branch_length, List.length_append, List.length_cons,
                List.length_nil] at he'
              omega
            · have he' := congrArg List.length he
              simp only [branch_length] at he'
              omega
          refine ⟨branch d, .fork hl hbr (.leaf hside.1) rr, prefix_refl _, ?_⟩
          change 0 + rr.cost + (if branch d = branch j ++ [false] ∨ branch d = r then 1 else 0) ≤
            0 + P.cost
          simpa only [if_neg hdup, Nat.zero_add, Nat.add_zero] using hc
      | succ k =>
          have hk' : k ≤ bs.length := by simpa using hk
          have hb : d + (bs.length - k) + P.height ≤ H := by
            simpa using hh
          obtain ⟨r, rr, hr, hc⟩ := ih (j + 1) d k hside.2 (by omega) hk' hb
          refine ⟨branch d, .fork hl hr (.leaf hside.1) rr, prefix_refl _, ?_⟩
          change 0 + rr.cost + (if branch d = branch j ++ [false] ∨ branch d = r then 1 else 0) ≤
            k + 1 + P.cost
          split_ifs <;> omega

theorem canonical_attains {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (T : Shape) :
    ∃ r, ∃ M : Placement (caterpillar bs a) (pad bs (clone a T)) r,
      M.cost = optimum T bs.length := by
  obtain ⟨k, hk, he⟩ := optimum_attained T bs.length
  obtain ⟨P, hh, hc⟩ := dp_attained T k
  obtain ⟨r, M, _, hM⟩ := pad_build (caterpillar_anchor bs a) bs P 0 0 k
    (caterpillar_sides bs a) (by omega) hk (by omega)
  have hlow := placement_lower (caterpillar_target hn) M
  exact ⟨r, M, by omega⟩

/-- Exact optimization over all binary species trees and all weak maps. -/
theorem mdmt_exact {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    IsLeast (Achievable a bs T) (optimum T bs.length) := by
  constructor
  · obtain ⟨r, M, he⟩ := canonical_attains hn T
    exact ⟨caterpillar bs a, caterpillar_target hn, r, M.weaken, by simpa using he⟩
  · intro c hc
    rcases hc with ⟨S, ht, r, M, rfl⟩
    exact weak_placement_lower ht M

end ClonalMDMT
