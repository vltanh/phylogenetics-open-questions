module

public import QfmExact.Five

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


def Rooted.changeNames (e : Equiv.Perm ℕ) : Rooted → Rooted
  | .leaf a => .leaf (e a)
  | .fork l r => .fork (l.changeNames e) (r.changeNames e)

theorem Rooted.changed (e : Equiv.Perm ℕ) (p : Rooted) :
    (p.changeNames e).leaves = p.leaves.map e := by
  induction p <;> simp_all [changeNames, leaves]

def Tree.changeNames (e : Equiv.Perm ℕ) (t : Tree) : Tree :=
  ⟨e t.anchor,t.root.changeNames e,by
    rw [Rooted.changed]
    exact t.distinct.map e.injective⟩

private theorem mapped (e : Equiv.Perm ℕ) (l : List ℕ) :
    (l.map e).toFinset = l.toFinset.image e := by
  ext a; simp

theorem Tree.changed (e : Equiv.Perm ℕ) (t : Tree) :
    (t.changeNames e).taxa = t.taxa.image e := by
  simp [Tree.changeNames,Tree.taxa,Rooted.changed,mapped]

private theorem changed_clades (e : Equiv.Perm ℕ) (p : Rooted) :
    (p.changeNames e).clades = p.clades.image (Finset.image e) := by
  induction p with
  | leaf => simp [Rooted.changeNames,Rooted.clades]
  | fork L R a b =>
    simp [Rooted.changeNames,Rooted.clades,a,b,Rooted.changed,image_union,mapped]

private theorem changed_splits (e : Equiv.Perm ℕ) (t : Tree) :
    (t.changeNames e).splits = t.splits.image (Finset.image e) := by
  simp only [Tree.splits,Tree.changed,show (t.changeNames e).root = t.root.changeNames e from rfl,
    changed_clades,image_union,image_image,Function.comp_def,image_sdiff _ _ e.injective]

private theorem changed_pair (e : Equiv.Perm ℕ) (t : Tree) (W C : Side) :
    C.image e ∈ (treeQuartet (t.changeNames e) (W.image e)).pairs ↔
      C ∈ (treeQuartet t W).pairs := by
  rw [treePair,treePair,changed_splits,card_image_of_injective _ e.injective]
  simp only [mem_image,exists_exists_and_eq_and,← image_inter _ _ e.injective,
    (image_injective e.injective).eq_iff]

private theorem changed_sum (e : Equiv.Perm ℕ) (t : Tree) (f g : Quartet → ℕ)
    (h : ∀ W, f (treeQuartet (t.changeNames e) (W.image e)) = g (treeQuartet t W)) :
    tally (Input.ofTree (t.changeNames e) (fun _ => 1)) f =
      tally (Input.ofTree t (fun _ => 1)) g := by
  rw [tally_tree,tally_tree,Tree.changed]
  have eq : t.taxa.image e = t.taxa.map e.toEmbedding := (map_eq_image e.toEmbedding t.taxa).symm
  rw [eq,powersetCard_map,sum_map]
  simp only [prod_const_one,one_mul]
  refine sum_congr rfl ?_
  intro W _
  change f (treeQuartet _ (W.map e.toEmbedding)) = _
  rw [map_eq_image]
  exact h W

private noncomputable abbrev unit (t : Tree) := Input.ofTree t (fun _ => 1)

private theorem changed_sat (e : Equiv.Perm ℕ) (t : Tree) (A : Side) :
    (unit (t.changeNames e)).satisfied (A.image e) = (unit t).satisfied A := by
  let f (B : Side) (q : Quartet) := decide (B ∩ q.support ∈ q.pairs)
  refine (tally_test _ (f (A.image e))).symm.trans
    ((changed_sum e t _ _ ?_).trans (tally_test _ (f A)))
  intro W
  simp only [f,show ∀ t W, (treeQuartet t W).support = W from fun _ _ => rfl,
    ← image_inter _ _ e.injective,changed_pair]

private theorem changed_score (e : Equiv.Perm ℕ) (t : Tree) (A : Side) :
    (unit (t.changeNames e)).score (A.image e) = (unit t).score A := by
  have h : (unit (t.changeNames e)).violated (A.image e) = (unit t).violated A := by
    let f (B : Side) (q : Quartet) := decide ((B ∩ q.support).card = 2) &&
      !(decide (B ∩ q.support ∈ q.pairs))
    refine (tally_test _ (f (A.image e))).symm.trans
      ((changed_sum e t _ _ ?_).trans (tally_test _ (f A)))
    intro W
    simp only [f,show ∀ t W, (treeQuartet t W).support = W from fun _ _ => rfl,
      ← image_inter _ _ e.injective,changed_pair,card_image_of_injective _ e.injective]
  rw [Input.score,Input.score,h,changed_sat]

private theorem changed_flip (e : Equiv.Perm ℕ) (A : Side) (x : ℕ) :
    flip (A.image e) (e x) = (flip A x).image e := by
  simp [flip,e.injective.eq_iff,apply_ite (Finset.image e),image_erase e.injective]

private theorem changed_feasible (e : Equiv.Perm ℕ) (t : Tree) (A : Side) :
    Feasible (unit (t.changeNames e)) (A.image e) ↔ Feasible (unit t) A := by
  change A.image e ⊆ (t.changeNames e).taxa ∧ _ ↔ _
  simp only [Feasible,show ∀ t, (unit t).taxa = t.taxa from fun _ => rfl,Tree.changed,
    image_subset_image_iff e.injective,← image_sdiff _ _ e.injective,
    card_image_of_injective _ e.injective]

private theorem changed_eligible (e : Equiv.Perm ℕ) (t : Tree) (A L : Side) (x : ℕ) :
    Eligible (unit (t.changeNames e)) (A.image e) (L.image e) (e x) ↔
      Eligible (unit t) A L x := by
  simp [Eligible,show ∀ t, (unit t).taxa = t.taxa from fun _ => rfl,Tree.changed,changed_flip,
    changed_feasible,e.injective.eq_iff]

private theorem changed_screen (e : Equiv.Perm ℕ) (t : Tree) (A L : Side) (z : ℤ)
    (n : ℕ) (s : Screen (unit (t.changeNames e)) z (A.image e) (L.image e) n) :
    Screen (unit t) z A L n := by
  induction n generalizing A L with
  | zero => exact False.elim s
  | succ n ih =>
    rw [Screen] at s ⊢
    obtain ⟨x,hx⟩ := s.1
    obtain ⟨x,rfl⟩ := e.surjective x
    refine ⟨⟨x,(changed_eligible e t A L x).mp hx⟩,?_⟩
    intro y b
    have p : Best (unit (t.changeNames e)) (A.image e) (L.image e) (e y) := by
      refine ⟨(changed_eligible e t A L y).mpr b.1,?_⟩
      intro w hw
      obtain ⟨w,rfl⟩ := e.surjective w
      simpa only [RankLE,changed_flip,changed_score,changed_sat] using
        b.2 w ((changed_eligible e t A L w).mp hw)
    have k := s.2 _ p
    rw [changed_flip,changed_score,← image_insert] at k
    exact k.imp_right fun a => ih _ _ a

theorem checked_labels (e : Equiv.Perm ℕ) (t : Tree)
    (s : Checked (t.changeNames e) (fun _ => 1)) : Checked t (fun _ => 1) := by
  intro A f ne
  have n : A.image e ∉ (t.changeNames e).splits := by
    rw [changed_splits]
    simpa only [mem_image,(image_injective e.injective).eq_iff,exists_eq_right] using ne
  have k := s _ ((changed_feasible e t A).mpr f) n
  change Screen (unit (t.changeNames e)) ((unit (t.changeNames e)).score (A.image e))
    (A.image e) ∅ (t.changeNames e).taxa.card at k
  rw [Tree.changed,card_image_of_injective _ e.injective,changed_score] at k
  exact changed_screen e t A ∅ _ _ (by simpa only [image_empty] using k)

end QfmExact
