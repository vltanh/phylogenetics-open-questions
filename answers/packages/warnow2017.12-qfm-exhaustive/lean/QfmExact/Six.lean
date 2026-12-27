module

public import QfmExact.Relabel

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def supports : List Side :=
  [{0,1,2,3},{0,1,2,4},{0,1,2,5},{0,1,3,4},{0,1,3,5},{0,1,4,5},
   {0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{1,2,3,4},{1,2,3,5},
   {1,2,4,5},{1,3,4,5},{2,3,4,5}]

private instance feasibleDec (i : Input) (A : Side) : Decidable (Feasible i A) := by
  unfold Feasible; infer_instance

private instance eligibleDec (i : Input) (A L : Side) (x : ℕ) : Decidable (Eligible i A L x) := by
  unfold Eligible; infer_instance

private instance rankDec (i : Input) (A B : Side) : Decidable (RankLE i A B) := by
  unfold RankLE; infer_instance


private def instant (t : Tree) : Input :=
  ⟨t.taxa,supports.map (fun V => (treeQuartet t V,1))⟩

private def test (i : Input) (z : ℤ) (A L : Side) : ℕ → Bool
  | 0 => false
  | n+1 => decide (∃ x ∈ i.taxa, Eligible i A L x) &&
    decide (∀ x ∈ i.taxa, Eligible i A L x →
      (∀ y ∈ i.taxa, Eligible i A L y → RankLE i (flip A y) (flip A x)) →
      z < i.score (flip A x) ∨ test i z (flip A x) (insert x L) n = true)

private def passesAll (t : Tree) : Bool :=
  decide (∀ A ∈ t.taxa.powerset, Feasible (instant t) A → A ∉ t.splits →
    test (instant t) ((instant t).score A) A ∅ 6 = true)

private def forms : ℕ → List ℕ → List Rooted
  | 0, _ => []
  | _+1, [] => []
  | _+1, [x] => [.leaf x]
  | n+1, x::y::xs =>
    let l := x::y::xs
    (List.range (l.length-1)).flatMap fun k =>
      (forms n (l.take (k+1))).flatMap fun a =>
        (forms n (l.drop (k+1))).map fun b => .fork a b

private def fromRoot (p : Rooted) : Tree :=
  if h : (0::p.leaves).Nodup then ⟨0,p,h⟩ else caterpillar


private def snowflake : Tree :=
  ⟨0,.fork (.leaf 1) (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 4) (.leaf 5))),
    by decide⟩

private def changes : List (List (ℕ × ℕ)) :=
  [[], [(3,5)], [(3,5),(2,3)], [(3,4),(2,5)], [(0,2)], [(3,5),(0,2)],
   [(1,2),(0,3)], [(2,3),(0,3)], [(1,3),(0,4)], [(2,4),(1,3),(0,4)],
   [(3,4),(1,2),(0,4)], [(2,4),(1,5)]]

private def perm (l : List (ℕ × ℕ)) : Equiv.Perm ℕ :=
  l.foldl (fun e p => e.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)

private theorem orbits : ∀ p ∈ forms 5 [1,2,3,4,5], ∃ s ∈ changes,
    ∃ u ∈ [caterpillar,snowflake], let t := (fromRoot p).changeNames (perm s)
    t.taxa = u.taxa ∧ t.splits = u.splits := by decide +kernel

private theorem cat_passes : passesAll caterpillar = true := by decide +kernel
private theorem snow_passes : passesAll snowflake = true := by decide +kernel


private theorem positive_length (p : Rooted) : 0 < p.leaves.length := by
  induction p with
  | leaf a => simp [Rooted.leaves]
  | fork L R a b => simp only [Rooted.leaves,List.length_append]; omega

private theorem in_forms (p : Rooted) (n : ℕ) (le : p.leaves.length ≤ n) :
    p ∈ forms n p.leaves := by
  induction p generalizing n with
  | leaf x =>
    cases n <;> simp [Rooted.leaves,forms] at *
  | fork L R a b =>
    have lp := positive_length L
    have rp := positive_length R
    rw [Rooted.leaves,List.length_append] at le
    cases n with
    | zero => omega
    | succ n =>
      let l := L.leaves ++ R.leaves
      have eq : forms (n+1) l = (List.range (l.length-1)).flatMap fun k =>
          (forms n (l.take (k+1))).flatMap fun a =>
            (forms n (l.drop (k+1))).map fun b => .fork a b := by
        have sz : 2 ≤ l.length := by unfold l; rw [List.length_append]; omega
        generalize l = w at *
        cases w with
        | nil => simp at sz
        | cons x w => cases w <;> simp [forms] at *
      rw [Rooted.leaves,eq]
      have len : l.length = L.leaves.length + R.leaves.length := List.length_append
      refine List.mem_flatMap.mpr ⟨L.leaves.length-1,List.mem_range.mpr (by omega),?_⟩
      rw [Nat.sub_add_cancel lp]
      unfold l
      rw [List.take_left,List.drop_left]
      exact List.mem_flatMap.mpr ⟨L,a n (by omega),List.mem_map.mpr ⟨R,b n (by omega),rfl⟩⟩

private theorem test_sound (z : ℤ) (A L : Side) (n : ℕ) (p : test i z A L n = true) :
    Screen i z A L n := by
  induction n generalizing A L with
  | zero => simp [test] at p
  | succ n ih =>
    rw [test] at p
    simp only [Bool.and_eq_true,decide_eq_true_eq] at p
    rw [Screen]
    obtain ⟨x,_,e⟩ := p.1
    refine ⟨⟨x,e⟩,fun y h => ?_⟩
    exact (p.2 y (mem_sdiff.mp h.1.1).1 h.1 (fun w _ => h.2 w)).imp_right (ih _ _)

private theorem checked_form (u : Tree)
    (taxa : u.taxa = ([0,1,2,3,4,5] : List ℕ).toFinset)
    (cert : passesAll u = true) : Checked u (fun _ => 1) := by
  rw [passesAll,decide_eq_true_eq] at cert
  have same : Same (Input.ofTree u (fun _ => 1)) (instant u) := by
    have nodup : supports.Nodup := by decide +kernel
    have cover : u.taxa.powersetCard 4 = supports.toFinset := by rw [taxa]; decide +kernel
    refine ⟨rfl,fun f => ?_⟩
    rw [tally_tree,cover,List.sum_toFinset _ nodup]
    simp [instant,tally,List.map_map,Function.comp_def]
  intro A f ne
  apply (pass_screen_iff _ A f).mpr
  have h : Screen (instant u) ((instant u).score A) A ∅ (instant u).taxa.card := by
    have sz : (instant u).taxa.card = 6 := by
      change u.taxa.card = 6
      rw [taxa]
      decide
    rw [sz]
    exact test_sound _ _ _ _ (cert A (mem_powerset.mpr f.1) f ne)
  intro ms run
  obtain ⟨B,b,c⟩ := (pass_screen_iff (instant u) A f).mp h ms (same.pass run)
  exact ⟨_,b,by rw [same.score,same.score]; exact c⟩

private theorem from_list (t : Tree) (h : t.anchor :: t.root.leaves = [0,1,2,3,4,5]) :
    Checked t (fun _ => 1) := by
  obtain ⟨a,p,fresh⟩ := t
  change a::p.leaves = [0,1,2,3,4,5] at h
  obtain ⟨ha,eq⟩ := List.cons.inj h
  subst a
  have k := in_forms p 5 (by rw [eq]; decide)
  rw [eq] at k
  obtain ⟨s,_,u,hu,eq1,eq2⟩ := orbits p k
  have t : (⟨0,p,fresh⟩ : Tree) = fromRoot p := by rw [fromRoot,dite_eq_left fresh]
  rw [t]
  apply checked_labels (perm s)
  have cu : Checked u (fun _ => 1) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact checked_form _ (by decide) cat_passes
    exact checked_form _ (by decide) snow_passes
  unfold Checked Input.ofTree at cu ⊢
  rw [eq1,eq2]
  exact cu

theorem six_screen (tree : Tree) (size : tree.taxa.card = 6) :
    Checked tree (fun _ => 1) := by
  let l := tree.anchor :: tree.root.leaves
  have sz : l.length = 6 := by
    unfold Tree.taxa at size
    rwa [List.toFinset_card_of_nodup tree.distinct] at size
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair l.get (fun i => i.val)
    tree.distinct.injective_get Fin.val_injective
  apply checked_labels e
  apply from_list
  rw [show (tree.changeNames e).root = tree.root.changeNames e from rfl,Rooted.changed]
  change l.map e = _
  have k : l.map e = List.ofFn (fun i : Fin l.length => i.val) := by
    have v := List.map_ofFn (f := l.get) (g := e)
    rw [List.ofFn_get] at v
    exact v.trans (congrArg List.ofFn (funext he))
  rw [k,sz]
  decide

end QfmExact
