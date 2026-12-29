module
public import Growth.SampleSize
import Mathlib.Tactic

/-! # A leaf-group bound on sparse deletions

Suppress single-child chains in the tree of internal vertices. Each terminal
caterpillar contributes one group and each nonempty remaining chain one more.
A vector of deletion counts on these groups reconstructs a restriction.
-/
@[expose] public section
namespace LeafGrowth.Deletions
open Finset SampleSize

private def outcome (t : Tree) : Option ℕ → Prop
  | none => True
  | some z => z ∈ deck t

private def join : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some x, some y => some (fork x y)

private def kept : Option ℕ → ℕ
  | none => 0
  | some x => size x

private theorem kept_join (x y) : kept (join x y) = kept x + kept y := by
  cases x <;> cases y <;> simp [join, kept]

private theorem split {x y z} (hz : outcome (.node x y) z) :
    ∃ a b, outcome x a ∧ outcome y b ∧ join a b = z := by
  cases z with
  | none => exact ⟨none,none,trivial,trivial,rfl⟩
  | some z =>
    rcases mem_merge.mp hz with hx|hy|⟨a,ha,b,hb,rfl⟩
    · exact ⟨some z,none,hx,trivial,rfl⟩
    · exact ⟨none,some z,trivial,hy,rfl⟩
    · exact ⟨some a,some b,ha,hb,rfl⟩

private def wrap : ℕ → Option ℕ → Option ℕ
  | 0, z => z
  | r+1, z => join (some 0) (wrap r z)

private theorem kept_wrap (r z) : kept (wrap r z) = r + kept z := by
  induction r with
  | zero => simp [wrap]
  | succ r ih => rw [wrap, kept_join, ih]; change size 0 + _ = _; rw [size]; omega

private theorem pad_cases (r t z) (h : outcome (pad r t) z) :
    ∃ j ≤ r, ∃ u, outcome t u ∧ wrap j u = z := by
  induction r generalizing z with
  | zero => exact ⟨0,by omega,z,h,rfl⟩
  | succ r ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := split h
    obtain ⟨j,hj,u,hu,rfl⟩ := ih _ hb
    cases a with
    | none => exact ⟨j,by omega,u,hu,rfl⟩
    | some s =>
      have : s = 0 := by simpa [outcome,L,deck] using ha
      subst s
      exact ⟨j+1,by omega,u,hu,rfl⟩

/-- Compress chains immediately above each cherry and each bifurcation. -/
private inductive Piece where
  | tip (extra : ℕ)
  | branch (chain : ℕ) (left right : Piece)

private def Piece.tree : Piece → Tree
  | .tip n => pad (n+1) L
  | .branch r x y => pad r (.node x.tree y.tree)

private def Piece.addLeaf : Piece → Piece
  | .tip n => .tip (n+1)
  | .branch r x y => .branch (r+1) x y

private theorem tree_add (p : Piece) : p.addLeaf.tree = .node L p.tree := by cases p <;> rfl

private theorem represent (t : Tree) :
    t = L ∨ ∃ p : Piece, leaves p.tree = leaves t ∧ deck p.tree = deck t := by
  induction t with
  | leaf => exact Or.inl rfl
  | node x y ix iy =>
    right
    rcases ix with rfl|⟨a,ha,da⟩ <;> rcases iy with rfl|⟨b,hb,db⟩
    · exact ⟨.tip 0,rfl,rfl⟩
    · exact ⟨b.addLeaf, by simp [tree_add,leaves,hb], by simp [tree_add,deck,db]⟩
    · exact ⟨a.addLeaf, by simp [tree_add,leaves,ha,Nat.add_comm],
        by simp [tree_add,deck,da,merge_comm]⟩
    · exact ⟨.branch 0 a b, by simp [Piece.tree,pad,leaves,ha,hb],
        by simp [Piece.tree,pad,deck,da,db]⟩

private def Piece.cherries : Piece → ℕ
  | .tip _ => 1
  | .branch _ x y => x.cherries + y.cherries

private def Piece.groups : Piece → ℕ
  | .tip _ => 1
  | .branch r x y => (if r = 0 then 0 else 1) + x.groups + y.groups

private theorem group_bounds (p : Piece) :
    p.groups + 1 ≤ 2*p.cherries ∧ p.groups + p.cherries ≤ leaves p.tree := by
  induction p with
  | tip n => simp [Piece.groups,Piece.cherries,Piece.tree,pad_size,L,leaves]
  | branch r x y ix iy =>
    simp only [Piece.groups,Piece.cherries,Piece.tree,pad_size,leaves]
    split_ifs <;> omega

private def Piece.decode : Piece → List ℕ → Option ℕ
  | .tip n, ds => wrap (n+2-ds.headD 0) none
  | .branch r x y, ds =>
    let tail := if r = 0 then ds else ds.tail
    let core := join (x.decode (tail.take x.groups)) (y.decode (tail.drop x.groups))
    wrap (if r = 0 then 0 else r-ds.headD 0) core

private theorem wrap_leaf (j : ℕ) : wrap j (some 0) = wrap (j+1) none := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (join (some 0)) ih

private theorem describe (p : Piece) (z) (hz : outcome p.tree z) :
    ∃ ds, ds.length = p.groups ∧ ds.sum + kept z = leaves p.tree ∧ p.decode ds = z := by
  induction p generalizing z with
  | tip n =>
    obtain ⟨j,hj,u,hu,rfl⟩ := pad_cases (n+1) L z hz
    obtain ⟨i,hi,e⟩ : ∃ i ≤ n+2, wrap i none = wrap j u := by
      cases u with
      | none => exact ⟨j,by omega,rfl⟩
      | some s =>
        have : s = 0 := by simpa [outcome,L,deck] using hu
        subst s
        exact ⟨j+1,by omega,(wrap_leaf j).symm⟩
    rw [← e]
    refine ⟨[n+2-i],rfl,?_,?_⟩
    · rw [kept_wrap]; simp [kept,Piece.tree,pad_size,L,leaves]; omega
    · simp [Piece.decode, show n+2-(n+2-i) = i by omega]
  | branch r x y ix iy =>
    obtain ⟨j,hj,u,hu,rfl⟩ := pad_cases r _ z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := split hu
    obtain ⟨dx,lx,sx,ex⟩ := ix _ ha
    obtain ⟨dy,ly,sy,ey⟩ := iy _ hb
    have et : (dx++dy).take x.groups = dx := by rw [← lx]; simp
    have ed : (dx++dy).drop x.groups = dy := by rw [← lx]; simp
    by_cases hr : r = 0
    · subst r
      have : j = 0 := by omega
      subst j
      exact ⟨dx++dy, by simp [Piece.groups,lx,ly],
        by simp [wrap,kept_join,Piece.tree,pad,leaves]; omega,
        by simp [Piece.decode,wrap,et,ed,ex,ey]⟩
    · refine ⟨(r-j)::(dx++dy),?_,?_,?_⟩
      · simp [Piece.groups,hr,lx,ly]; omega
      · simp [kept_wrap,kept_join,Piece.tree,pad_size,leaves]; omega
      · simp [Piece.decode,hr,et,ed,ex,ey,show r-(r-j)=j by omega]

/-- Weak compositions. At a positive sum, the first part is zero or is
obtained by incrementing the first part of a smaller composition. -/
private def vectors : ℕ → ℕ → Finset (List ℕ)
  | g, 0 => {List.replicate g 0}
  | 0, _+1 => ∅
  | g+1, d+1 => ((vectors g (d+1)).image (0 :: ·)) ∪
      ((vectors (g+1) d).image (fun xs => (xs.headD 0+1)::xs.tail))
termination_by g d => g+d

private theorem vectors_complete (g d : ℕ) (xs : List ℕ) (hl : xs.length = g) (hs : xs.sum = d) :
    xs ∈ vectors g d := by
  cases d with
  | zero =>
    have e : xs = List.replicate g 0 := by
      rw [← hl]
      apply List.eq_replicate_of_mem
      intro a ha
      have h := List.single_le_sum (fun i _ => Nat.zero_le i) a ha
      omega
    simp [vectors,e]
  | succ d =>
    cases xs with
    | nil => simp at hs
    | cons a xs =>
      subst g
      simp only [List.length_cons, vectors]
      cases a with
      | zero =>
        exact mem_union_left _ (mem_image.mpr ⟨xs,vectors_complete _ _ _ rfl (by simpa using hs),rfl⟩)
      | succ a =>
        apply mem_union_right
        refine mem_image.mpr ⟨a::xs,vectors_complete _ _ _ rfl ?_,rfl⟩
        simp at hs ⊢; omega
termination_by g+d
decreasing_by
  all_goals simp_all
  all_goals omega

private theorem vectors_card (g d : ℕ) : (vectors g d).card ≤ g.multichoose d := by
  cases d with
  | zero => simp [vectors]
  | succ d =>
    cases g with
    | zero => simp [vectors]
    | succ g =>
      rw [vectors,Nat.multichoose_succ_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans (vectors_card g (d+1))) (card_image_le.trans (vectors_card (g+1) d)))
termination_by g+d

/-- Every host satisfies the stars-and-bars bound for deleting d leaves. -/
theorem deletion_upper (t : Tree) (d : ℕ) (hn : 2 ≤ leaves t) (hd : d ≤ leaves t) :
    (layer t (leaves t-d)).card ≤ (((2*leaves t-1)/3+d-1).choose d) := by
  rcases represent t with rfl|⟨p,hp,dp⟩
  · simp [L,leaves] at hn
  have gr := group_bounds p
  have hg : p.groups ≤ (2*leaves t-1)/3 := by omega
  have sub : ((layer t (leaves t-d)).image some) ⊆ (vectors p.groups d).image p.decode := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hm,hs⟩ := mem_filter.mp hz
    obtain ⟨ds,hl,hd',he⟩ := describe p (some z) (by simpa [outcome,dp] using hm)
    change ds.sum + size z = _ at hd'
    exact mem_image.mpr ⟨ds,vectors_complete _ _ ds hl (by omega),he⟩
  calc
    _ = ((layer t (leaves t-d)).image some).card := (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := (card_le_card sub).trans card_image_le
    _ ≤ _ := vectors_card p.groups d
    _ ≤ _ := by rw [Nat.multichoose_eq]; exact Nat.choose_le_choose d (by omega)

private inductive Choice where
  | keep | dropLeaf | shrink
  deriving DecidableEq

private def Choice.word : Choice → List ℕ
  | .keep => [0,1]
  | .dropLeaf => [1]
  | .shrink => [0,0]

private def emit (c : Choice) (z : ℕ) := readWord c.word z

private def decodePair (v : ℕ) : Choice × ℕ :=
  let q := Nat.unpair (v-1)
  if q.1 = 1 then (.dropLeaf,q.2) else
    let r := Nat.unpair (q.2-1)
    if r.1 = 1 then (.keep,r.2) else (.shrink,r.2)

private theorem decode_emit (c : Choice) {z : ℕ} (hz : 2 ≤ z) :
    decodePair (emit c z) = (c,z) := by
  cases c <;> simp [emit,Choice.word,readWord,decodePair,fork,
    min_eq_left (show 1 ≤ z by omega),max_eq_right (show 1 ≤ z by omega)]

private theorem emit_large (c : Choice) (z : ℕ) : z ≤ emit c z := tail_le c.word z

private def pairHost : ℕ → Tree → Tree
  | 0, b => b
  | t+1, b => attach [L,C] (pairHost t b)

private theorem pairHost_size (t b) : leaves (pairHost t b) = 3*t+leaves b := by
  induction t with
  | zero => simp [pairHost]
  | succ t ih =>
    change 1+(2+leaves (pairHost t b)) = _
    rw [ih]; omega

private def codes (z : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, 0 => {z}
  | 0, _+1 => ∅
  | t+1, 0 => (codes z t 0).image (emit .keep)
  | t+1, d+1 => (codes z t (d+1)).image (emit .keep) ∪
      ((codes z t d).image (emit .dropLeaf) ∪ (codes z t d).image (emit .shrink))

private theorem codes_valid {z b} (hz : z ∈ deck b) (t d : ℕ) :
    ∀ u ∈ codes z t d, z ≤ u ∧ u ∈ deck (pairHost t b) ∧ size u + d = 3*t+size z := by
  have step {t d u} (c : Choice) (hu : u ∈ codes z t d)
      (ih : ∀ u ∈ codes z t d, z ≤ u ∧ u ∈ deck (pairHost t b) ∧ size u+d=3*t+size z) :
      z ≤ emit c u ∧ emit c u ∈ deck (pairHost (t+1) b) ∧
      size (emit c u) + (d + if c = .keep then 0 else 1) = 3*(t+1)+size z := by
    obtain ⟨hl,hm,hs⟩ := ih _ hu
    refine ⟨hl.trans (emit_large ..), read_mem (js := [L,C]) (u := c.word) ?_ hm, ?_⟩
    · cases c <;> decide
    · have h0 : size 0 = 1 := by rw [size]
      have h1 : size 1 = 2 := by decide +kernel
      cases c <;> simp [emit,Choice.word,readWord,h0,h1] <;> omega
  induction t generalizing d with
  | zero =>
    cases d <;> simp [codes,pairHost,hz]
  | succ t ih =>
    cases d with
    | zero =>
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact step .keep hv (ih 0)
    | succ d =>
      intro u hu
      rcases mem_union.mp hu with h|h
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact step .keep hv (ih _)
      · rcases mem_union.mp h with h|h
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          exact step .dropLeaf hv (ih _)
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          exact step .shrink hv (ih _)

private theorem codes_card {z b} (hz : z ∈ deck b) (hl : 2 ≤ z) (t d : ℕ) :
    (codes z t d).card = 2^d * t.choose d := by
  have inv (t d) (x) (hx : x ∈ codes z t d) (c : Choice) :
      decodePair (emit c x) = (c,x) := decode_emit c (hl.trans (codes_valid hz t d _ hx).1)
  have count (t d c) : ((codes z t d).image (emit c)).card = (codes z t d).card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have h := congrArg decodePair e
    rw [inv t d x hx c,inv t d y hy c] at h
    exact (Prod.mk.inj h).2
  have apart (t d e) (a c : Choice) (hac : a ≠ c) :
      Disjoint ((codes z t d).image (emit a)) ((codes z t e).image (emit c)) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,eq⟩ := mem_image.mp hv
    have h := congrArg decodePair eq
    rw [inv t e y hy c,inv t d x hx a] at h
    exact hac (Prod.mk.inj h).1.symm
  induction t generalizing d with
  | zero => cases d <;> simp [codes]
  | succ t ih =>
    cases d with
    | zero => simp [codes,count,ih]
    | succ d =>
      rw [codes,card_union_of_disjoint (disjoint_union_right.mpr
        ⟨apart _ _ _ _ _ (by decide : Choice.keep ≠ .dropLeaf),apart _ _ _ _ _ (by decide : Choice.keep ≠ .shrink)⟩),
        card_union_of_disjoint (apart _ _ _ _ _ (by decide : Choice.dropLeaf ≠ .shrink))]
      simp only [count,ih,Nat.choose_succ_succ,pow_succ]
      ring

private def full : Tree → ℕ
  | .leaf => 0
  | .node x y => fork (full x) (full y)

private theorem full_mem (t : Tree) : full t ∈ deck t := by
  induction t with
  | leaf => simp [full,deck]
  | node x y hx hy => exact mem_merge.mpr (.inr (.inr ⟨_,hx,_,hy,rfl⟩))

private theorem full_size (t : Tree) : size (full t) = leaves t := by
  induction t with
  | leaf => rw [full,size,leaves]
  | node x y hx hy => simp [full,leaves,hx,hy]

/-- A single explicit host realizes the finite lower bound at every deletion count. -/
theorem deletion_lower (n : ℕ) (hn : 3 ≤ n) : ∃ t : Tree, leaves t = n ∧
    ∀ d : ℕ, 2^d * ((n-3)/3).choose d ≤ (layer t (n-d)).card := by
  let m := (n-3)/3
  let b := pad ((n-3)%3) H
  have hb : leaves b = (n-3)%3+3 := by rw [show b=pad ((n-3)%3) H from rfl,pad_size]; rfl
  have hn' : 3*m + leaves b = n := by dsimp [m]; omega
  have hlarge : 2 ≤ full b := by
    have hs := full_size b
    have h0 : size 0 = 1 := by rw [size]
    have h1 : size 1 = 2 := by decide +kernel
    by_contra! h
    interval_cases e : full b <;> simp_all
  refine ⟨pairHost m b,(pairHost_size m b).trans hn',?_⟩
  intro d
  rw [← codes_card (full_mem b) hlarge m d]
  apply card_le_card
  intro z hz
  obtain ⟨_,hz',hs⟩ := codes_valid (full_mem b) m d _ hz
  exact mem_filter.mpr ⟨hz',by rw [full_size] at hs; omega⟩

end LeafGrowth.Deletions
