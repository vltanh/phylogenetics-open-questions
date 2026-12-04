module

public import TripletQueries.Defs

public section
namespace TripletQueries

mutual
  def networkLabels : Network → List Nat
    | .leaf x => [x]
    | .split a b => networkLabels a ++ networkLabels b
    | .gall l r b => forestLabels l ++ forestLabels r ++ networkLabels b

  def forestLabels : List Network → List Nat
    | [] => []
    | a :: l => networkLabels a ++ forestLabels l
end

private theorem chain_labels (xs : List Tree) (u : Tree) :
    (chain xs u).leaves = xs.flatMap Tree.leaves ++ u.leaves := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.join (chain xs u)).leaves = _
    simp [Tree.leaves, ih, List.append_assoc]

private theorem bare_labels (xs : List Tree) :
    (bare xs).elim [] Tree.leaves = xs.flatMap Tree.leaves := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : bare xs with
    | none =>
      rw [h] at ih
      change ([] : List Nat) = xs.flatMap Tree.leaves at ih
      rw [bare, h]
      simp only [Option.elim, List.flatMap_cons, ← ih, List.append_nil]
    | some t =>
      rw [h] at ih
      change t.leaves = xs.flatMap Tree.leaves at ih
      rw [bare, h]
      simp only [Option.elim, Tree.leaves, List.flatMap_cons, ih]

private theorem fork_bare_labels (u : Tree) (xs : List Tree) :
    (fork u (bare xs)).leaves = u.leaves ++ xs.flatMap Tree.leaves := by
  rw [← bare_labels]
  cases bare xs <;> simp [fork, Tree.leaves]

theorem networkLabels_switching {N : Network} {t : Tree} (h : Switching N t) :
    (networkLabels N).Perm t.leaves := by
  induction h using Switching.rec
    (motive_2 := fun ns ts _ => (forestLabels ns).Perm (ts.flatMap Tree.leaves)) with
  | leaf => rfl
  | split hs ht is it => exact is.append it
  | @left left right bottom ls rs u _ _ _ il ir ib =>
    rw [networkLabels, fork_bare_labels, chain_labels]
    apply ((il.append ir).append ib).trans
    simpa only [List.append_assoc] using
      List.Perm.append_left (ls.flatMap Tree.leaves)
        (List.perm_append_comm : (rs.flatMap Tree.leaves ++ u.leaves).Perm _)
  | @right left right bottom ls rs u _ _ _ il ir ib =>
    rw [networkLabels, fork_bare_labels, chain_labels]
    apply ((il.append ir).append ib).trans
    rw [List.append_assoc]
    exact List.perm_append_comm
  | nil => rfl
  | cons hs ht is it => exact is.append it

private def starts (s : List Nat) : List Nat := List.range (s.length+1)

private def packs (make : List Nat → List Network) : Nat → List Nat → List (List Network)
  | 0, s => if s.isEmpty then [[]] else []
  | k+1, s => if s.isEmpty then [[]] else (starts s).flatMap fun i =>
      (make (s.take i)).flatMap fun a =>
        (packs make k (s.drop i)).map fun tail => a :: tail

/-- A one-side gall with one side subtree supplies either order of a binary
join. Using that orientation represents all binary roots with the same
ordered label list while avoiding redundant candidates. -/
private def joinAtRoot (forest : List Network) : List Network :=
  match forest.reverse with
  | [] => []
  | b :: rest =>
    match rest.reverse with
    | [] => []
    | [a] => [Network.gall [a] [] b]
    | a :: a' :: as =>
      let side := a :: a' :: as
      (List.range (side.length+1)).map fun i => Network.gall (side.take i) (side.drop i) b

private def networkCandidates : Nat → List Nat → List Network
  | 0, _ => []
  | k+1, s =>
    (match s with
      | [x] => [Network.leaf x]
      | _ => []) ++
    (packs (networkCandidates k) s.length s).flatMap joinAtRoot

private theorem labels_nonempty {N : Network} : (networkLabels N).length > 0 := by
  refine Network.rec (motive_2 := fun _ => True) (fun _ => by simp [networkLabels])
    ?_ ?_ trivial (fun _ _ _ _ => trivial) N
  · intro a b ha hb
    simp [networkLabels, List.length_append]
    omega
  · intro l r b _ _ hb
    simp [networkLabels, List.length_append]
    omega

private theorem forestLabels_append (l r : List Network) :
    forestLabels (l++r) = forestLabels l ++ forestLabels r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [forestLabels, ih, List.append_assoc]

private theorem forest_length_le {l : List Network} : l.length ≤ (forestLabels l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : 0 < (networkLabels a).length := labels_nonempty
    simp [forestLabels, List.length_append]
    omega

private theorem labels_lt_forest_length {a : Network} {l : List Network}
    (ha : a ∈ l) : (networkLabels a).length ≤ (forestLabels l).length := by
  induction l with
  | nil => simp at ha
  | cons head tail ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · simp [forestLabels]
    · simp [forestLabels, List.length_append]
      exact le_trans (ih ht) (Nat.le_add_left _ _)

private theorem mem_packs (make : List Nat → List Network) (l : List Network) (k : Nat)
    (h : l.length ≤ k) (hmake : ∀ a ∈ l, a ∈ make (networkLabels a)) :
    l ∈ packs make k (forestLabels l) := by
  induction l generalizing k with
  | nil => cases k <;> simp [forestLabels, packs]
  | cons a l ih =>
    have ha : 0 < (networkLabels a).length := labels_nonempty
    cases k with
    | zero => simp at h
    | succ k =>
      let i := (networkLabels a).length
      have hle : l.length ≤ k := by simp at h; omega
      have hne : (forestLabels (a::l)).isEmpty = false := by
        cases h' : (forestLabels (a::l)) with
        | nil =>
          have hz := forest_length_le (l := a::l)
          simp [h'] at hz
        | cons => rfl
      rw [packs, ite_eq_right (by simp [hne])]
      refine List.mem_flatMap.mpr ⟨i,?_ ,?_⟩
      · rw [starts, List.mem_range]
        change (networkLabels a).length < (networkLabels a ++ forestLabels l).length + 1
        simp
      · simp only [forestLabels, i, List.take_append_length, List.drop_append_length]
        exact List.mem_flatMap.mpr ⟨a, hmake a List.mem_cons_self,
          List.mem_map.mpr ⟨l, ih k hle (fun b hb => hmake b (List.mem_cons_of_mem _ hb)),rfl⟩⟩

private theorem mem_root_gall (l r : List Network) (b : Network)
    (hne : l ≠ [] ∨ r ≠ []) (hcan : (l++r).length = 1 → r = []) :
    Network.gall l r b ∈ joinAtRoot (l++r++[b]) := by
  have hr : (l ++ r ++ [b]).reverse = b :: (l ++ r).reverse := by simp
  rw [joinAtRoot, hr]
  simp only [List.reverse_reverse]
  cases hs : l ++ r with
  | nil =>
    have ⟨hl,hr⟩ := List.append_eq_nil_iff.mp hs
    exact (hne.elim (fun h => h hl) (fun h => h hr)).elim
  | cons a rest =>
    cases rest with
    | nil =>
      have hr := hcan (by rw [hs]; rfl)
      subst r
      simp only [List.append_nil] at hs
      simp [hs]
    | cons z zs =>
      apply List.mem_map.mpr
      refine ⟨l.length, ?_, ?_⟩
      · rw [← hs]
        simp
      · rw [← hs, List.take_append_length, List.drop_append_length]

private def InEveryCandidatesList (N : Network) : Prop :=
  ∀ k, (networkLabels N).length ≤ k → N ∈ networkCandidates k (networkLabels N)

private theorem represented (N : Network) :
    ∃ R, networkLabels R = networkLabels N ∧ InEveryCandidatesList R ∧
      ∀ t, Switching N t → Switching R t := by
  refine Network.rec (motive_2 := fun l => ∃ r, forestLabels r = forestLabels l ∧
    r.length = l.length ∧ (∀ N ∈ r, InEveryCandidatesList N) ∧
    ∀ ts, SwitchedList l ts → SwitchedList r ts) ?_ ?_ ?_ ?_ ?_ N
  · intro x
    refine ⟨.leaf x, rfl, ?_, fun _ h => h⟩
    intro k hk
    cases k with
    | zero => simp [networkLabels] at hk
    | succ k =>
      rw [networkLabels, networkCandidates]
      exact List.mem_append_left _ List.mem_cons_self
  · intro a b
    rintro ⟨a',ha,ea,sa⟩ ⟨b',hb,eb,sb⟩
    refine ⟨.gall [a'] [] b', by simp [networkLabels,forestLabels,ha,hb], ?_, ?_⟩
    · intro k hk
      have ha' : 0 < (networkLabels a').length := labels_nonempty
      have hb' : 0 < (networkLabels b').length := labels_nonempty
      have hsum : (networkLabels a').length + (networkLabels b').length ≤ k := by
        simpa [networkLabels,forestLabels,List.length_append] using hk
      cases k with
      | zero => omega
      | succ k =>
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨[a',b'], ?_, mem_root_gall [a'] [] b' (Or.inl (by simp)) (fun _ => rfl)⟩
        rw [show networkLabels (.gall [a'] [] b') = forestLabels [a',b'] by
          simp [networkLabels,forestLabels]]
        apply mem_packs
        · exact forest_length_le
        · intro u hu
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
          rcases hu with rfl | rfl
          · exact ea _ (by omega)
          · exact eb _ (by omega)
    · intro t ht
      cases ht with
      | split hs ht => exact .left (.cons (sa _ hs) .nil) .nil (sb _ ht)
  · intro l r b
    rintro ⟨l',hl,hll,al,sl⟩ ⟨r',hr,hrr,ar,sr⟩ ⟨b',hb,ab,sb⟩
    by_cases h : l' = [] ∧ r' = []
    · obtain ⟨rfl,rfl⟩ := h
      have hl₀ : l = [] := List.eq_nil_of_length_eq_zero hll.symm
      have hr₀ : r = [] := List.eq_nil_of_length_eq_zero hrr.symm
      subst l; subst r
      refine ⟨b', by simpa [networkLabels,forestLabels] using hb,ab,?_⟩
      intro t ht
      cases ht with
      | left hL hR hB =>
        cases hL; cases hR
        exact sb _ hB
      | right hL hR hB =>
        cases hL; cases hR
        exact sb _ hB
    · have hne : l' ≠ [] ∨ r' ≠ [] := not_and_or.mp h
      have candidate {l r : List Network} (hne : l ≠ [] ∨ r ≠ [])
          (hcan : (l++r).length = 1 → r=[])
          (hchildren : ∀ u ∈ l++r, InEveryCandidatesList u) :
          InEveryCandidatesList (.gall l r b') := by
        intro k hk
        let side := l++r
        have hs : 0 < (forestLabels side).length := by
          have hs' := forest_length_le (l := side)
          have hlen : 0 < side.length := by
            simp only [side,List.length_append]
            rcases hne with e | e
            · have hl := List.length_pos_of_ne_nil e
              omega
            · have hr := List.length_pos_of_ne_nil e
              omega
          omega
        have hb' : 0 < (networkLabels b').length := labels_nonempty
        have hlabel : forestLabels (side++[b']) = networkLabels (.gall l r b') := by
          simp only [forestLabels_append, networkLabels, side, forestLabels, List.append_nil]
        have hsum : (forestLabels side).length + (networkLabels b').length ≤ k := by
          simpa only [← hlabel, forestLabels_append, forestLabels, List.append_nil,
            List.length_append] using hk
        cases k with
        | zero => omega
        | succ k =>
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨side++[b'], ?_, mem_root_gall l r b' hne hcan⟩
          rw [← hlabel]
          apply mem_packs _ _ _ forest_length_le
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · have hu' := labels_lt_forest_length hu
            exact hchildren _ hu _ (by omega)
          · simp at hu
            subst u
            exact ab _ (by omega)
      by_cases flip : l' = [] ∧ r'.length = 1
      · obtain ⟨rfl,hr₁⟩ := flip
        obtain ⟨a',rfl⟩ : ∃ a', r' = [a'] := by
          cases r' with
          | nil => simp at hr₁
          | cons z zs =>
            have hz : zs = [] := by simpa using hr₁
            exact ⟨z, by rw [hz]⟩
        have hl₀ : l = [] := List.eq_nil_of_length_eq_zero hll.symm
        subst l
        refine ⟨.gall [a'] [] b', ?_, candidate (Or.inl (by simp)) (fun _ => rfl)
          (by intro u hu; exact ar _ (by simpa using hu)), ?_⟩
        · simp [networkLabels,forestLabels,← hr,hb]
        · intro t ht
          cases ht with
          | left hL hR hB =>
            cases hL
            exact .right (sr _ hR) .nil (sb _ hB)
          | right hL hR hB =>
            cases hL
            exact .left (sr _ hR) .nil (sb _ hB)
      · have hcan : (l'++r').length = 1 → r'=[] := by
          intro hlen
          by_contra hn
          have hrpos := List.length_pos_of_ne_nil hn
          have hsum := List.length_append (as := l') (bs := r')
          exact flip ⟨List.eq_nil_of_length_eq_zero (by omega), by omega⟩
        have hchildren : ∀ u ∈ l'++r', InEveryCandidatesList u := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact al _ hu
          · exact ar _ hu
        refine ⟨.gall l' r' b', by simp only [networkLabels,hl,hr,hb],
          candidate hne hcan hchildren, ?_⟩
        intro t ht
        cases ht with
        | left hL hR hB => exact .left (sl _ hL) (sr _ hR) (sb _ hB)
        | right hL hR hB => exact .right (sl _ hL) (sr _ hR) (sb _ hB)
  · exact ⟨[], rfl, rfl, by simp, fun _ h => h⟩
  · intro a l
    rintro ⟨a',ha,aa,sa⟩ ⟨l',hl,hll,al,sl⟩
    refine ⟨a'::l', by simp [forestLabels,ha,hl], by simp [hll], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact aa
      · exact al u hu
    · intro t ht
      cases ht with
      | cons ha hl => exact .cons (sa _ ha) (sl _ hl)

mutual
  private def switchedTrees : Network → List Tree
    | .leaf x => [.leaf x]
    | .split a b => (switchedTrees a).flatMap fun s =>
        (switchedTrees b).map fun t => Tree.join s t
    | .gall l r b => (switchedForests l).flatMap fun ls =>
        (switchedForests r).flatMap fun rs =>
          (switchedTrees b).flatMap fun u =>
            [fork (chain ls u) (bare rs), fork (chain rs u) (bare ls)]

  private def switchedForests : List Network → List (List Tree)
    | [] => [[]]
    | a :: l => (switchedTrees a).flatMap fun t =>
        (switchedForests l).map fun ts => t :: ts
end

private theorem switching_mem {N : Network} {t : Tree} (h : Switching N t) :
    t ∈ switchedTrees N := by
  induction h using Switching.rec (motive_2 := fun ns ts _ => ts ∈ switchedForests ns) with
  | leaf => simp [switchedTrees]
  | split hs ht is it =>
    exact List.mem_flatMap.mpr ⟨_,is,List.mem_map.mpr ⟨_,it,rfl⟩⟩
  | left hl hr hb il ir ib =>
    exact List.mem_flatMap.mpr ⟨_,il,List.mem_flatMap.mpr ⟨_,ir,
      List.mem_flatMap.mpr ⟨_,ib,by simp⟩⟩⟩
  | right hl hr hb il ir ib =>
    exact List.mem_flatMap.mpr ⟨_,il,List.mem_flatMap.mpr ⟨_,ir,
      List.mem_flatMap.mpr ⟨_,ib,by simp⟩⟩⟩
  | nil => simp [switchedForests]
  | cons hs ht is it =>
    exact List.mem_flatMap.mpr ⟨_,is,List.mem_map.mpr ⟨_,it,rfl⟩⟩

private def Tree.clades : Tree → List Tree
  | .leaf x => [.leaf x]
  | .join a b => .join a b :: (a.clades++b.clades)

private theorem Tree.self_mem_clades (t : Tree) : t ∈ t.clades := by
  cases t <;> simp [Tree.clades]

private theorem subtree_mem_clades {s t : Tree} (h : Subtree s t) :
    s ∈ t.clades := by
  induction h with
  | here => exact Tree.self_mem_clades _
  | left h ih =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
  | right h ih =>
    exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)

private structure RequiredTriplet where
  cell : Cell 5
  a : Fin 5
  b : Fin 5
  out : Fin 5
  mem_a : a ∈ cell.val
  mem_b : b ∈ cell.val
  neq_a : a ≠ out
  neq_b : b ≠ out
  out_eq : out = five true cell

private def requiredTriplet (cell : Cell 5) (a b out : Fin 5)
    (ha : a ∈ cell.val) (hb : b ∈ cell.val) (ea : a ≠ out) (eb : b ≠ out)
    (ho : out = five true cell) : RequiredTriplet :=
  ⟨cell,a,b,out,ha,hb,ea,eb,ho⟩

-- These five entries suffice for the contradiction.
private def fiveCells : List RequiredTriplet :=
  [requiredTriplet ⟨{0,1,3},by decide⟩ 0 1 3 (by decide) (by decide)
      (by decide) (by decide) (by decide),
   requiredTriplet ⟨{0,2,4},by decide⟩ 0 2 4 (by decide) (by decide)
      (by decide) (by decide) (by decide),
   requiredTriplet ⟨{0,3,4},by decide⟩ 3 4 0 (by decide) (by decide)
      (by decide) (by decide) (by decide),
   requiredTriplet ⟨{1,3,4},by decide⟩ 1 4 3 (by decide) (by decide)
      (by decide) (by decide) (by decide),
   requiredTriplet ⟨{2,3,4},by decide⟩ 2 3 4 (by decide) (by decide)
      (by decide) (by decide) (by decide)]

private def checksCell (q : RequiredTriplet) (s : Tree) : Bool :=
  s.leaves.contains q.a.val && s.leaves.contains q.b.val && !s.leaves.contains q.out.val

private def checksBadTable (N : Network) : Bool :=
  let profiles := switchedTrees N
  fiveCells.all fun q => profiles.any fun t => t.clades.any (checksCell q)

private theorem fits_implies_check {N : Network} (h : Fits N (five true)) :
    checksBadTable N = true := by
  apply List.all_eq_true.mpr
  intro q _
  obtain ⟨t,s,ht,hs,hout,hin⟩ := h.2 q.cell
  apply List.any_eq_true.mpr
  refine ⟨t,switching_mem ht,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨s,subtree_mem_clades hs,?_⟩
  have ha := hin q.a q.mem_a (q.out_eq ▸ q.neq_a)
  have hb := hin q.b q.mem_b (q.out_eq ▸ q.neq_b)
  simpa [checksCell,ha,hb,q.out_eq] using hout
private def allFiveNetworks : List Network :=
  (List.range 5).permutations'.flatMap (networkCandidates 5)

private theorem surveyed {N : Network} (h : Fits N (five true)) :
    ∃ R ∈ allFiveNetworks, Fits R (five true) := by
  obtain ⟨R,he,hc,transfer⟩ := represented N
  obtain ⟨t,ht,hl⟩ := h.1
  have hp := (networkLabels_switching (transfer t ht)).trans hl
  have hlen : (networkLabels R).length ≤ 5 := by simpa using hp.length_eq.le
  refine ⟨R, List.mem_flatMap.mpr ⟨networkLabels R, List.mem_permutations'.mpr hp, hc _ hlen⟩,
    ⟨t,transfer t ht,hl⟩, ?_⟩
  intro q
  obtain ⟨t,s,ht,hs,hout,hin⟩ := h.2 q
  exact ⟨t,s,transfer t ht,hs,hout,hin⟩

private def orders : List (List Nat) := (List.range 5).permutations'

private theorem orders_length : orders.length = 120 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
private theorem checked_order (i : Fin 120) :
    (networkCandidates 5 (orders[i.val]'(by rw [orders_length]; exact i.isLt))).any
      checksBadTable = false := by
  fin_cases i <;> decide +kernel

private theorem negative_certificate : allFiveNetworks.any checksBadTable = false := by
  apply List.any_eq_false.mpr
  intro N hN
  obtain ⟨order, ho, hN'⟩ := List.mem_flatMap.mp hN
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (show order ∈ orders from ho)
  have hi' : i < 120 := orders_length ▸ hi
  have h := checked_order ⟨i,hi'⟩
  rw [eq] at h
  exact List.any_eq_false.mp h _ hN'

theorem five_negative : Valid (five true) ∧ ¬ Positive (five true) := by
  have valid : ∀ q : Cell 5, five true q ∈ q.val := by decide +kernel
  refine ⟨valid, ?_⟩
  rintro ⟨_,N,hN⟩
  obtain ⟨R,hr,hf⟩ := surveyed hN
  have hYes : allFiveNetworks.any checksBadTable = true :=
    List.any_eq_true.mpr ⟨R,hr,fits_implies_check hf⟩
  have hNo := negative_certificate
  simp [hYes] at hNo

end TripletQueries
