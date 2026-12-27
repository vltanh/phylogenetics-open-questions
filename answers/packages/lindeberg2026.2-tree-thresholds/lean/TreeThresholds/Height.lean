module

public import TreeThresholds.Shift
public import TreeThresholds.HeightDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X] {T : RankedTree X} {c : Finset X} {n : ℕ}

lemma rise_bounded (t : Rises T c n) : c ∈ T.clusters ∧ n ≤ T.rank c := by
  induction t with
  | base h => exact ⟨h,Nat.zero_le _⟩
  | step _ sub k ih =>
    exact ⟨k,Nat.succ_le_of_lt (lt_of_le_of_lt ih.2 (T.rankStrictlyIncreases _ ih.1 _ k sub))⟩

lemma longest_spec (hc : c ∈ T.clusters) :
    Rises T c (Longest T c) ∧ Longest T c ≤ T.rank c := by
  classical
  exact ⟨Nat.findGreatest_spec (Nat.zero_le _) (Rises.base hc),Nat.findGreatest_le _⟩

lemma rise_le (t : Rises T c n) : n ≤ Longest T c := by
  classical
  exact Nat.le_findGreatest (rise_bounded t).2 t

noncomputable def normalize (T : RankedTree X) : RankedTree X where
  clusters := T.clusters
  rank := Longest T
  hasRoot := T.hasRoot
  nonempty := T.nonempty
  singletonLeaf x := by
    obtain ⟨hx,hr⟩ := T.singletonLeaf x
    exact ⟨hx,Nat.eq_zero_of_le_zero ((longest_spec hx).2.trans hr.le)⟩
  laminar := T.laminar
  rankStrictlyIncreases a ha b hb hab :=
    rise_le (.step (longest_spec ha).1 hab hb)

/-- `thm:minheight` Longest chains realize the combinatorial height. -/
theorem height_rank (i : Input X) (t : RankedTree X) (ht : SatisfiesTree i t) :
    Rises t univ (Longest t univ) ∧
      (∀ n, Rises t univ n → n ≤ Longest t univ) ∧
      Longest t univ ≤ t.rank univ ∧
      ∃ u : RankedTree X, u.clusters = t.clusters ∧ SatisfiesTree i u ∧
        u.rank univ = Longest t univ := by
  obtain ⟨h,k⟩ := longest_spec t.hasRoot
  exact ⟨h,fun _ => rise_le,k,normalize t,rfl,ht,rfl⟩

lemma min_entry [Nontrivial X] (d : X → X → ℕ) :
    ∃ m, (∀ x y, x ≠ y → m ≤ d x y) ∧ ∃ x y, x ≠ y ∧ d x y = m := by
  let pairs := (univ : Finset (X × X)).filter (fun a => a.1 ≠ a.2)
  have ne : pairs.Nonempty := by
    obtain ⟨x,y,e⟩ := exists_pair_ne X
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨⟨x,y⟩,k,h⟩ := exists_min_image pairs (fun a => d a.1 a.2) ne
  exact ⟨d x y,fun a b e => h (a,b) (mem_filter.mpr ⟨mem_univ _,e⟩),
    x,y,(mem_filter.mp k).2,rfl⟩

/-- `thm:minheight` The singleton case has height zero. -/
theorem singleton_height (t : RankedTree X) (h : Fintype.card X = 1) :
    t.rank univ = 0 := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp ((card_univ (α:=X)).trans h)
  rw [hx]
  exact (t.singletonLeaf x).2

/-- `thm:minheight` The saturated table gives a minimum-height tree without another solve. -/
theorem one_pass (i : Input X) (h : ℕ) (many : 1 < Fintype.card X)
    (ok : Safe i (Saturated i h)) :
    ∃ d m, Saturated i h = OfDistance d ∧ Greatest i h d ∧
      (∀ x y, x ≠ y → m ≤ d x y) ∧ (∃ x y, x ≠ y ∧ d x y = m) ∧
      Greatest i (h+1-m) (fun x y => d x y - (m-1)) ∧
      (∃ T : RankedTree X, Encodes T (fun x y => d x y - (m-1)) ∧
        SatisfiesTree i T ∧ Longest T univ = h+1-m) ∧
      ∀ t : RankedTree X, SatisfiesTree i t → h+1-m ≤ Longest t univ := by
  let : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨he,hc⟩ := complete (final_round i h) ok
  obtain ⟨d,hd,ed⟩ := input_laws he
  have hg : Greatest i h d := by
    refine ⟨hd,(constraints_iff hd).mp (ed ▸ hc),?_⟩
    intro f hf hs x y
    have step : Saturated i h (d x y) x y := by rw [ed]; exact le_rfl
    exact sound (output_laws hf) ((constraints_iff hf).mpr hs) _ _ _ _ step
  obtain ⟨m,lower,hit⟩ := min_entry d
  obtain ⟨shift,bound⟩ := minimum_height_from_greatest i h m d hg lower hit
  have actual (t : RankedTree X) (ht : SatisfiesTree i t) : h+1-m ≤ Longest t univ :=
    bound (normalize t) ht
  obtain ⟨T,k,l⟩ := ball_tree shift.1
  have ht := (lca_comparisons _ _ i k).mpr shift.2.1
  exact ⟨d,m,ed,hg,lower,hit,shift,⟨T,k,ht,le_antisymm
    ((height_rank _ _ ht).2.2.1.trans l) (actual T ht)⟩,actual⟩

end TreeThresholdsDraft.Proof
