module
public import SmallDuplication.Hierarchy
public import SmallDuplication.Score

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}

variable {S : Quartet n → Split} {T : Hierarchy S} {Q : Quartet n} {f : Fin 4 → Fin v}

lemma IsBinaryTree.direction (g : IsBinaryTree G) (e : Edge G)
    (h : G.adjacent a b) : FacesRoot e a b ∨ FacesRoot e b a := by
  rcases g.cover h e.val.1 with h'|h'
  · exact .inr ⟨g.rev h,by
      have d : b ≠ e.val.1 := by intro t; rw [← t] at h'; exact g.away h h'
      simpa [d]⟩
  · exact .inl ⟨h,by
      have d : a ≠ e.val.1 := by intro t; rw [← t] at h'; exact g.away (g.rev h) h'
      simpa [d]⟩

private lemma group_side (H : SortedTree G T) (adm : Admitted H.root Q f)
    {i j k : Fin 4} (d : i ≠ j) (e : i ≠ k) (m : j ≠ k)
    (cut : FacesRoot H.root a b)
    (l : Side G a b (f i)) (r : Side G a b (f j)) (s : Side G b a (f k)) :
    Groups T.clades (Q i) (Q j) (Q k) := by
  let trip : Fin 3 ↪ Fin 4 := ⟨![i,j,k],by
    intro x y; fin_cases x <;> fin_cases y <;> simp [d,e,m,Ne.symm d,Ne.symm e,Ne.symm m]⟩
  have eq : (fun t => f (trip t)) = ![f i,f j,f k] := by
    funext t; fin_cases t <;> rfl
  have spec := adm.2 trip
  rw [eq] at spec
  exact H.triples _ _ _ _ _ _ (Q.val.injective.ne d) (Q.val.injective.ne e)
    (Q.val.injective.ne m) (adm.1 i) (adm.1 j) (adm.1 k) spec a b cut l r s

private lemma group_pair (H : SortedTree G T) (adm : Admitted H.root Q f)
    {i j k l : Fin 4} (d : i ≠ j) (e : i ≠ k) (m : j ≠ k) (r : i ≠ l) (p : j ≠ l)
    (cut : FacesRoot H.root a b)
    (hi : Side G a b (f i)) (hj : Side G a b (f j))
    (hk : Side G b a (f k)) (hl : Side G b a (f l)) :
    ClusterCut T.clades (Q i) (Q j) (Q k) (Q l) := by
  obtain ⟨A,hA,iA,jA,kA⟩ := group_side H adm d e m cut hi hj hk
  obtain ⟨B,hB,iB,jB,lB⟩ := group_side H adm d r p cut hi hj hl
  rcases T.nested A hA B hB _ iA iB with sub|sub
  · exact ⟨A,hA,iA,jA,kA,fun h => lB (sub h)⟩
  · exact ⟨B,hB,iB,jB,fun h => kA (sub h),lB⟩

private lemma support (g : IsBinaryTree G) (H : SortedTree G T) (adm : Admitted H.root Q f)
    {i j k l : Fin 4} (d : i ≠ j) (e : i ≠ k) (m : j ≠ k) (r : i ≠ l) (p : j ≠ l)
    (z : k ≠ l) (u : Edge G) (h : separated u (f i) (f j) (f k) (f l)) :
    ClusterCut T.clades (Q i) (Q j) (Q k) (Q l) ∨ ClusterCut T.clades (Q k) (Q l) (Q i) (Q j) := by
  rcases h with ⟨hi,hj,hk,hl⟩|⟨hi,hj,hk,hl⟩
  · rcases g.direction H.root u.property with t|t
    · exact .inl (group_pair H adm d e m r p t hi hj hk hl)
    · exact .inr (group_pair H adm z e.symm r.symm m.symm p.symm t hk hl hi hj)
  · rcases g.direction H.root (g.rev u.property) with t|t
    · exact .inl (group_pair H adm d e m r p t hi hj hk hl)
    · exact .inr (group_pair H adm z e.symm r.symm m.symm p.symm t hk hl hi hj)

theorem sorted_split {v n : ℕ} {G : GeneTree v n} {S : Quartet n → Split} {T : Hierarchy S}
    (g : IsBinaryTree G) (H : SortedTree G T) (e : Edge G) (minE : RootMinimum e)
    (Q : Quartet n) (f : Fin 4 → Fin v) (s : Split) (ha : Admitted e Q f)
    (hd : Displays G f s) : s = S Q := by
  have adm := (H.invariant e minE Q f).mpr ha
  apply T.quartet
  obtain ⟨u,hu⟩ := hd
  cases s
  · exact support g H adm (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u hu
  · exact support g H adm (i := 0) (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u hu
  · exact support g H adm (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u hu

end SmallDuplication
