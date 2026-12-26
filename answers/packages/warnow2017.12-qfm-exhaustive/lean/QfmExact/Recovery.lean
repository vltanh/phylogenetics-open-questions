module

public import QfmExact.Small

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

private def Correct (i : Input) (F : Splits) :=
  Runs i F ∧ ∀ out, Runs i out → out = F

private theorem star_case (e : i.taxa = t.taxa) (sz : t.taxa.card = 3) :
    Correct i t.splits := by
  have le : i.taxa.card ≤ 3 := by rw [e,sz]
  have h : star i.taxa = t.splits := by rw [e,three_star sz]
  refine ⟨h ▸ Runs.base le,?_⟩
  intro out r
  cases r with
  | base => exact h
  | divide hn => omega

private theorem recursive_case (hi : Same i (Input.ofTree t m)) (sz : 4 ≤ t.taxa.card)
    (pos : PositiveMass t.taxa m) (checked : 5 ≤ t.taxa.card → Checked t m)
    (ih : ∀ (u : Tree) (m' : ℕ → ℕ) (j : Input), u.taxa.card < t.taxa.card →
      3 ≤ u.taxa.card → TotalMass u.taxa m' = TotalMass t.taxa m →
      PositiveMass u.taxa m' → Same j (Input.ofTree u m') →
      (Descends i m → Descends j m') → Correct j u.splits) :
    Correct i t.splits := by
  have e : i.taxa = t.taxa := hi.1
  have sz' : 4 ≤ i.taxa.card := by rwa [e]
  have child (A : Side) (d : ℕ) (a : A ∈ t.splits) (f : Feasible i A)
      (dA : d ∈ i.taxa \ A) {S : Side}
      (terminal : Refines i S A ∨ Refines i S (i.taxa \ A)) :
      Correct (i.restrict A d) (projected (insert d A) t.splits) := by
    have path : Descends i m → Descends (i.restrict A d) (childMass i.taxa A m d) :=
      fun h => .child h f dA terminal
    rw [e] at path dA
    obtain ⟨u,hu,he,same⟩ := contraction t m A d a dA f.2.1
    rw [← he]
    have le := f.2.1
    have hi' : 2 ≤ (t.taxa \ A).card := by rw [← e]; exact f.2.2
    have eq := card_sdiff_add_card_eq_card (side_sub a)
    have n : u.taxa.card = A.card + 1 := by rw [hu,card_insert_of_notMem (mem_sdiff.mp dA).2]
    obtain ⟨pos',mass⟩ := mass_contract _ _ m d (side_sub a) dA pos
    rw [← hu] at pos' mass
    exact ih u _ _ (by omega) (by omega) mass pos' ((hi.restrict A d).trans same) path
  have divide (A : Side) (d q : ℕ) (a : A ∈ t.splits) (f : Feasible i A)
      (l : d ∈ i.taxa \ A) (r : q ∈ A) {S : Side} (terminal : Refines i S A) :
      Correct (i.restrict A d) (projected (insert d A) t.splits) ∧
      Correct (i.restrict (i.taxa \ A) q) (projected (insert q (i.taxa \ A)) t.splits) ∧
      lift A (i.taxa \ A) d (projected (insert d A) t.splits) ∪
        lift (i.taxa \ A) A q (projected (insert q (i.taxa \ A)) t.splits) = t.splits := by
    have ee := Finset.sdiff_sdiff_eq_self f.1
    have hf : Feasible i (i.taxa \ A) := ⟨sdiff_subset,f.2.2,by rw [ee]; exact f.2.1⟩
    have ha : i.taxa \ A ∈ t.splits := by rw [e]; exact Tree.reverse a
    refine ⟨child _ _ a f l (.inl terminal),
      child _ _ ha hf (by rwa [ee]) (S := S) (.inr (by rwa [ee])),?_⟩
    rw [e] at l ⊢
    exact glue_projected _ _ _ _ a l r
  have term (B A : Side) (h : AdmissibleStart i B) (r : Refines i B A) :
      A ∈ t.splits ∧ Feasible i A := by
    obtain ⟨a,hf⟩ := terminal_edge pos sz checked (hi.init.mp h) (hi.refine r)
    exact ⟨a,by unfold Feasible; rw [e]; exact hf⟩
  constructor
  · obtain ⟨B,hB⟩ := admissible_exists t m pos sz
    have b := hi.init.mpr hB
    obtain ⟨A,ref⟩ := refinement_exists i B b.1
    obtain ⟨a,f⟩ := term _ _ b ref
    obtain ⟨d,l⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) f.2.2)
    obtain ⟨q,r⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) f.2.1)
    obtain ⟨left,right,glue⟩ := divide _ _ _ a f l r ref
    exact glue ▸ Runs.divide sz' b ref l r left.1 right.1
  intro out run
  cases run with
  | base hn => omega
  | divide _ b ref l r p q =>
    obtain ⟨a,f⟩ := term _ _ b ref
    obtain ⟨left,right,glue⟩ := divide _ _ _ a f l r ref
    rw [left.2 _ p,right.2 _ q,glue]

private theorem recurse (t : Tree) (m : ℕ → ℕ) (i : Input) (sz : 3 ≤ t.taxa.card)
    (pos : PositiveMass t.taxa m) (hi : Same i (Input.ofTree t m))
    (prune : Prop) (path : prune → Descends i m)
    (tests : ∀ u : Tree, ∀ w : ℕ → ℕ, PositiveMass u.taxa w →
      TotalMass u.taxa w = TotalMass t.taxa m → u.taxa.card ≤ t.taxa.card →
      5 ≤ u.taxa.card → (prune → ∃ j, Descends j w ∧ Same j (Input.ofTree u w)) → Checked u w) : Correct i t.splits := by
  induction h : t.taxa.card using Nat.strong_induction_on generalizing t m i with
  | ind n ih =>
    by_cases e : t.taxa.card = 3
    · exact star_case hi.1 e
    apply recursive_case hi (by omega) pos (fun n => tests t m pos rfl le_rfl n
      (fun a => ⟨i,path a,hi⟩))
    intro u w j lt sz' eq pos' hj step
    apply ih _ (lt.trans_eq h) u w j sz' pos' hj (fun a => step (path a)) _ rfl
    intro p q hp hm hc
    exact tests p q hp (hm.trans eq) (le_trans hc lt.le)

theorem local_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = TotalMass tree.taxa mass → t.taxa.card ≤ tree.taxa.card →
      5 ≤ t.taxa.card → Checked t m) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact recurse tree mass _ binary positive ⟨rfl,fun _ => rfl⟩ False False.elim
    (fun u w p h e sz _ => tests u w p h e sz)

theorem screened_recovery (bound : ℕ) (screen : ScreenBound bound)
    (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (small : TotalMass tree.taxa mass ≤ bound) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact local_recovery tree mass binary positive fun t m p eq _ => screen t m p (eq ▸ small)

theorem path_recovery (tree : Tree) (binary : 3 ≤ tree.taxa.card)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = tree.taxa.card → 5 ≤ t.taxa.card →
      (∃ j, Descends j m ∧ Same j (Input.ofTree t m)) → Checked t m) :
    Runs (Input.ofTree tree (fun _ => 1)) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree (fun _ => 1)) out → out = tree.splits := by
  apply recurse tree _ _ binary (by intro _ _; exact Nat.one_pos) ⟨rfl,fun _ => rfl⟩
    True (fun _ => .root tree)
  intro t m p eq _ sz path
  exact tests t m p (by simpa [TotalMass] using eq) sz (path trivial)

end QfmExact
