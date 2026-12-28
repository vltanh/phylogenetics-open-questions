module
public import TransferRatio.Preserve
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s : Tree} {z : Block}

structure Replant (n : ℕ) (t : Tree) (b w : Block) (s : Tree) : Prop where
  tax : s.onTaxa n
  child : b ∈ s.clusters
  inside : t.restriction b = s.restriction b
  outside : t.restriction (t.labels \ b) = s.restriction (t.labels \ b)
  host : w ∈ s.clusters
  branch : b ∪ w ∈ s.clusters
  dis : Disjoint b w

theorem relocated (h : t.onTaxa n) (m : b ∈ t.clusters) (_p : b ≠ t.labels)
    (z : Block) (l : z.Nonempty) (y : z ⊆ t.labels \ b) :
    ∃ s w, Replant n t b w s ∧ Top s z w := by
  have a := below m
  have g : (t.labels \ b).Nonempty := l.mono y
  obtain ⟨r,j,k,e⟩ := extract h.1 g sdiff_subset
  obtain ⟨u,i,o,f⟩ := extract h.1 (occupied m) a
  obtain ⟨w,d⟩ := get_top j l (k.symm ▸ y)
  have z1 : Disjoint r.labels u.labels := by rw [o,k];exact sdiff_disjoint
  obtain ⟨s,x⟩ := plug j i z1 d.1
  have y1 := x.extra
  rw [o,f] at y1
  have y2 := x.keep
  rw [k,e] at y2
  refine ⟨_,w,⟨⟨x.nodup,?_⟩,?_,y1.symm,y2.symm,x.host,?_,?_⟩,
    d.transport l x.host x.keep⟩
  · rw [x.labels,k,o,sdiff_union_of_subset a,h.2]
  · rw [← o];exact x.guest
  · rw [← o];exact x.joint
  rw [← o];exact z1.symm.mono_right (below d.1)

theorem Replant.right (r : Replant n t b w s) (h : t.onTaxa n) :
    (t.mark n).restriction ((t.mark n).labels \ b) =
      (s.mark n).restriction ((t.mark n).labels \ b) := by
  have e := h.2.trans r.tax.2.symm
  have m : n ∉ b := fun i => r.tax.fresh (below r.child i)
  exact marked_residual h r.tax (by rw [← e];exact r.outside) m

theorem Replant.left (r : Replant n t b w s) (h : t.onTaxa n) :
    (t.mark n).restriction b = (s.mark n).restriction b := by
  have i := below r.child
  have e := h.2.trans r.tax.2.symm
  rw [restrict_old h.fresh (e.symm ▸ i),restrict_old r.tax.fresh i,r.inside]

theorem Replant.go (r : Replant n t b w s) (h : t.onTaxa n)
    (m : b ∈ t.clusters) (p : b ≠ t.labels) :
    ∃ k, Steps n t s k ∧ k ≤ 1 := by
  by_cases q : t.clusters = s.clusters
  · exact ⟨0,.zero h r.tax q,by decide⟩
  have g : Transfer n t s :=
    ⟨h,r.tax,q,b,m,r.child,p,r.inside,by rw [← h.2.trans r.tax.2.symm];exact r.outside⟩
  exact ⟨1,.succ (.zero h h rfl) g,le_rfl⟩

theorem outside_sub (g : IsAF t u p) (i : b ∈ p) (j : c ∈ p) (d : b ≠ c) :
    c ⊆ t.labels \ b := fun _ y =>
  mem_sdiff.mpr ⟨g.sub j y,disjoint_left.mp (g.2.2.2 _ i _ j d).1.symm y⟩

theorem Replant.keep (r : Replant n t b w s) (h : t.onTaxa n)
    (g : IsAF (t.mark n) u p) (i : b ∈ p) (j : c ∈ p) (d : b ≠ c) :
    (s.mark n).restriction c = u.restriction c :=
  (agree_cut (r.right h) (outside_sub g i j d)).symm.trans (g.2.2.1 _ j).2

theorem Replant.save (r : Replant n t b w s) (h : t.onTaxa n)
    (g : IsAF (t.mark n) u p) (i : b ∈ p) (j : c ∈ p) (d : b ≠ c)
    (l : a ∈ p) (q : b ≠ a) (e : c ≠ a) : Apart (s.mark n) c a :=
  Apart.transfer (g.2.2.2 _ j _ l e).2.1 h.marked (g.ok j) (g.ok l)
    (g.sub j) (g.sub l) (r.right h) (outside_sub g i j d) (outside_sub g i l q)

end TransferRatio
