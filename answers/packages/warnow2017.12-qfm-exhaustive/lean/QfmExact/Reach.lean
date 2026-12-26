module

public import QfmExact.Bounds

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


private theorem downhill {x : ℕ} (ref : Refines i A B)
    (eligible : Eligible i B ∅ x) : i.score (flip B x) ≤ i.score B := by
  obtain ⟨moves,p,n⟩ := ref.stopPass
  have h := (pass_iff.mp p).2
  cases moves with
  | nil => exact False.elim (trail_nil.mp h x eligible)
  | cons y ms =>
    have best := (trail_cons.mp h).1
    have pf : IsPrefixCut B (y::ms) (flip B y) :=
      prefix_cons.mpr (.inr (initial_cut _ _))
    have k := n _ pf
    rcases best.2 x eligible with s|⟨s,_⟩ <;> omega

private theorem stable (reg : Regular i) (f : Feasible i B)
    (r : Refines i A B ∨ Refines i A (i.taxa \ B)) (sz : 3 ≤ B.card)
    (x : ℕ) (hx : x ∈ B) :
    i.score (insert x (i.taxa \ B)) ≤ i.score (i.taxa \ B) := by
  have xx := f.1 hx
  have xout : x ∉ i.taxa \ B := fun e => (mem_sdiff.mp e).2 hx
  have eq : i.taxa \ B.erase x = insert x (i.taxa \ B) := by
    ext a
    simp; grind
  have om := Subset.trans (erase_subset x B) f.1
  have two : 2 ≤ (B.erase x).card := by rw [card_erase_of_mem hx]; omega
  have ge : 2 ≤ (insert x (i.taxa \ B)).card :=
    f.2.2.trans (card_le_card (subset_insert _ _))
  rcases r with left|right
  · rw [← eq,reg.reverse,reg.reverse]
    have e : Eligible i B ∅ x :=
      ⟨by simp [xx],by simp only [flip,hx,ite_true]; exact ⟨om,two,by rwa [eq]⟩⟩
    simpa [flip,hx] using downhill left e
  have e : Feasible i (insert x (i.taxa \ B)) := by
    rw [← eq]
    exact ⟨sdiff_subset,by rwa [eq],by rwa [Finset.sdiff_sdiff_eq_self om]⟩
  have eligible : Eligible i (i.taxa \ B) ∅ x :=
    ⟨by simp [xx],by simpa [flip,xout] using e⟩
  simpa [flip,xout] using downhill right eligible

private theorem inherited (h : Descends i m) :
    Regular i ∧ ProductSupports i m ∧ PositiveMass i.taxa m := by
  induction h with
  | root t => exact ⟨tree_regular _ _,tree_supports _ _,by intro x _; exact Nat.one_pos⟩
  | child _ cut fresh _ ih =>
    have nd := (mem_sdiff.mp fresh).2
    exact ⟨ih.1.restrict nd,arbitrary_supports _ _ _ _ cut.1 nd ih.2.1,
      (mass_contract _ _ _ _ cut.1 fresh ih.2.2).1⟩

theorem last_cut_obstruction (i : Input) (m : ℕ → ℕ) (path : Descends i m)
    (large : 4 ≤ i.taxa.card) (weighted : ∃ x ∈ i.taxa, m x ≠ 1) :
    LastCutTest i m := by
  cases path with
  | root t => simp at weighted
  | @child j n B S d prior cut fresh terminal =>
    have nd := (mem_sdiff.mp fresh).2
    obtain ⟨reg,prod,pos⟩ := inherited prior
    have sz : 3 ≤ B.card := by
      change 4 ≤ (insert d B).card at large
      rw [card_insert_of_notMem nd] at large
      omega
    have c : 2 ≤ (j.taxa \ B).sum n :=
      cut.2.2.trans (mass_bound (fun a ha => pos a (mem_sdiff.mp ha).1))
    change ∃ a ∈ insert d B, _
    refine ⟨d,mem_insert_self _ _,by simpa [childMass] using c,?_⟩
    change ∀ x ∈ (insert d B).erase d, (j.restrict B d).score {d,x} ≤
      ((childMass j.taxa B n d x *
        (((insert d B).erase d).erase x).sum (childMass j.taxa B n d) *
        (childMass j.taxa B n d d).choose 2 : ℕ) : ℤ)
    rw [erase_insert nd]
    intro x hx
    have same (y : ℕ) (hy : y ∈ B) : childMass j.taxa B n d y = n y := by
      have ne : y ≠ d := fun e => nd (e ▸ hy)
      simp [childMass,ne]
    have eq : (B.erase x).sum (childMass j.taxa B n d) = (B.erase x).sum n :=
      sum_congr rfl fun y hy => same y (mem_erase.mp hy).2
    rw [eq,same _ hx]
    simpa [childMass] using last_move reg prod cut.1 nd hx (stable reg cut terminal sz x hx)

theorem pruned_recovery (tree : Tree) (binary : 3 ≤ tree.taxa.card)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = tree.taxa.card → 6 ≤ t.taxa.card →
      ((∀ x ∈ t.taxa, m x = 1) ∨ LastCutTest (Input.ofTree t m) m) → Checked t m) :
    Runs (Input.ofTree tree (fun _ => 1)) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree (fun _ => 1)) out → out = tree.splits := by
  apply path_recovery tree binary
  rintro t m pos eq size ⟨j,path,hi⟩
  by_cases five : t.taxa.card = 5
  · exact five_screen t m five pos
  apply tests _ _ pos eq (by omega)
  by_cases unit : ∀ x ∈ t.taxa, m x = 1
  · exact .inl unit
  push Not at unit
  have e : j.taxa = t.taxa := hi.1
  have k := last_cut_obstruction j m path (by rw [e]; omega) (by rwa [e])
  right
  unfold LastCutTest at k ⊢
  simp only [hi.1,hi.score] at k
  exact k

end QfmExact
