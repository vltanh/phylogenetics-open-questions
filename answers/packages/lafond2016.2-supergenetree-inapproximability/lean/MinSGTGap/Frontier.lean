import MinSGTGap.Cost

namespace MinSGTGap
variable {A : Type*} [DecidableEq A]

theorem frontier_subtree (address : A → Path) {t u : Tree A}
    (hu : u ∈ frontier address t) : Subtree u t := by
  induction t with
  | leaf a =>
    have heq : u = .leaf a := by simpa [frontier] using hu
    exact heq
  | fork l r ihl ihr =>
    by_cases h : lca address (.fork l r) = []
    · have hm : u ∈ frontier address l ∨ u ∈ frontier address r := by
        simpa [frontier,h] using hu
      rcases hm with hl | hr
      · exact Or.inr (Or.inl (ihl hl))
      · exact Or.inr (Or.inr (ihr hr))
    · have heq : u = .fork l r := by simpa [frontier,h] using hu
      exact Or.inl heq

theorem frontier_lca_ne_nil (address : A → Path) {t u : Tree A}
    (h : ∀ a ∈ leaves t, address a ≠ []) (hu : u ∈ frontier address t) :
    lca address u ≠ [] := by
  induction t with
  | leaf a =>
    have heq : u = .leaf a := by simpa [frontier] using hu
    subst u
    exact h a (by simp [leaves])
  | fork l r ihl ihr =>
    by_cases hn : lca address (.fork l r) = []
    · have hm : u ∈ frontier address l ∨ u ∈ frontier address r := by
        simpa [frontier,hn] using hu
      rcases hm with hl | hr
      · exact ihl (fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))) hl
      · exact ihr (fun a ha => h a (Finset.mem_union.mpr (Or.inr ha))) hr
    · have heq : u = .fork l r := by simpa [frontier,hn] using hu
      simpa [heq] using hn

theorem frontier_cover (address : A → Path) {t : Tree A} {a : A}
    (ha : a ∈ leaves t) : ∃ u ∈ frontier address t, a ∈ leaves u := by
  induction t with
  | leaf x => exact ⟨.leaf x,by simp [frontier],ha⟩
  | fork l r ihl ihr =>
    by_cases h : lca address (.fork l r) = []
    · rcases Finset.mem_union.mp ha with hl | hr
      · rcases ihl hl with ⟨u,hu,hua⟩
        exact ⟨u,by simp [frontier,h,hu],hua⟩
      · rcases ihr hr with ⟨u,hu,hua⟩
        exact ⟨u,by simp [frontier,h,hu],hua⟩
    · exact ⟨.fork l r,by simp [frontier,h],ha⟩

theorem sideFrontier_mem (address : A → Path) (b : Bool) (t u : Tree A) :
    u ∈ sideFrontier address b t ↔
      u ∈ frontier address t ∧ (lca address u).head? = some b := by
  simp [sideFrontier]

theorem filter_sides (address : A → Path) (us : List (Tree A))
    (h : ∀ u ∈ us, lca address u ≠ []) :
    (us.filter (fun u => (lca address u).head? == some false)).length +
      (us.filter (fun u => (lca address u).head? == some true)).length = us.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have hn := h u (by simp)
    have hs : ∀ v ∈ us, lca address v ≠ [] := fun v hv => h v (by simp [hv])
    have hind := ih hs
    cases heq : lca address u with
    | nil => exact False.elim (hn heq)
    | cons b p => cases b <;> simp [heq,hind,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem sideFrontier_sum (address : A → Path) (t : Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) :
    (sideFrontier address false t).length + (sideFrontier address true t).length =
      (frontier address t).length := by
  exact filter_sides address (frontier address t)
    (fun _ hu => frontier_lca_ne_nil address h hu)

variable {V : Type*} [DecidableEq V]

/-- A pure clade cannot contain the same-side genes of two adjacent vertices.
The proof uses actual subtree laminarity and a displayed graph-gadget triple. -/
theorem pure_clade_independent (H : SimpleGraph V) (t u : Tree (V × Bool))
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (ht : Valid t) (hg : GraphConsistent H t) (hu : Subtree u t)
    (hn : lca address u ≠ []) {v w : V} {b : Bool}
    (hv : (v,b) ∈ leaves u) (hw : (w,b) ∈ leaves u) : ¬ H.Adj v w := by
  intro hedge
  rcases hg v w hedge b with ⟨c,hc,hv0,hv1,hwout⟩
  have hvc : (v,b) ∈ leaves c := by cases b <;> assumption
  have hvopp : (v,!b) ∈ leaves c := by cases b <;> assumption
  rcases subtree_laminar ht hu hc hv hvc with huc | hcu
  · exact hwout (subtree_leaves huc hw)
  · have hvoppu := subtree_leaves hcu hvopp
    have hb := lca_head_of_leaf address hv hn
    have hopp := lca_head_of_leaf address hvoppu hn
    rw [hhead] at hb hopp
    cases b <;> simp_all

theorem side_frontier_colorable (H : SimpleGraph V) (t : Tree (V × Bool))
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (ht : Valid t) (hg : GraphConsistent H t)
    (hfull : ∀ v b, (v,b) ∈ leaves t) (b : Bool) :
    Colorable H (sideFrontier address b t).length := by
  classical
  have hnonempty : ∀ a ∈ leaves t, address a ≠ [] := by
    intro a _ heq
    have hh := hhead a.1 a.2
    rw [heq] at hh
    cases hh
  have hcover : ∀ v : V, ∃ i : Fin (sideFrontier address b t).length,
      (v,b) ∈ leaves ((sideFrontier address b t).get i) := by
    intro v
    rcases frontier_cover address (hfull v b) with ⟨u,hu,hvu⟩
    have hn := frontier_lca_ne_nil address hnonempty hu
    have hh : (lca address u).head? = some b :=
      (lca_head_of_leaf address hvu hn).trans (hhead v b)
    have hside := (sideFrontier_mem address b t u).mpr ⟨hu,hh⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hside
    exact ⟨i, hi ▸ hvu⟩
  choose color hcolor using hcover
  refine ⟨color,?_⟩
  intro v w hedge heq
  let u := (sideFrontier address b t).get (color v)
  have humem : u ∈ sideFrontier address b t := List.get_mem _ _
  have hu := ((sideFrontier_mem address b t u).mp humem).1
  have hv : (v,b) ∈ leaves u := hcolor v
  have hw : (w,b) ∈ leaves u := by simpa [u,heq] using hcolor w
  exact pure_clade_independent H t u address hhead ht hg
    (frontier_subtree address hu) (frontier_lca_ne_nil address hnonempty hu) hv hw hedge

theorem full_lca_root [Nonempty V] (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (t : Tree (V × Bool)) (hfull : ∀ v b, (v,b) ∈ leaves t) : lca address t = [] := by
  classical
  by_contra hn
  let v : V := Classical.choice inferInstance
  have h0 := (lca_head_of_leaf address (hfull v false) hn).trans (hhead v false)
  have h1 := (lca_head_of_leaf address (hfull v true) hn).trans (hhead v true)
  have : (some false : Option Bool) = some true := h0.symm.trans h1
  cases this

end MinSGTGap
