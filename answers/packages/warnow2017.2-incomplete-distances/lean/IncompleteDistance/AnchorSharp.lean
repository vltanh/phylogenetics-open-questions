module

public import IncompleteDistance.Comb

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {U : Tree n a} {S : Clade n} {E : Mask n} {ε : ℝ} {g : ℝ} {x y z r : Fin n}

private def Covered (E : Mask n) (T : Tree n a) (S : Clade n) :=
  ∀ B ∈ T.clades, B ⊆ S → 1 < B.card →
    ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ observed E i j ∧ T.lca i j = B

private theorem joinLeaf (f : Frame T S g) {B : Clade n} (hB : B ∈ T.clades)
    (hC : insert z B ∈ T.clades) (hz : z ∉ B) (hx : x ∈ B) (ho : observed E z x)
    (cov : Covered E T B) :
    Covered E T (insert z B) ∧ T.lca z x = insert z B := by
  have h := f.tip z ((f.inside _ hC).2 (mem_insert_self z B))
  have eq : T.lca z x = insert z B := by
    have e : ({z} : Clade n) ∪ B = insert z B := singleton_union _ _
    rw [← e]
    exact f.lcaSpan h hB (e.symm ▸ hC) (by simp [hz]) (mem_singleton_self _) hx
  refine ⟨?_,eq⟩
  intro K hk hs nn
  by_cases zk : z ∈ K
  · have hb : ¬ K ⊆ B := fun k => hz (k zk)
    have sub : B ⊆ K := by
      rcases f.nested K hk B hB with h|h|h
      · contradiction
      · exact h
      have small : K ⊆ {z} := by
        intro i hi
        exact mem_singleton.mpr ((mem_insert.mp (hs hi)).resolve_right (disjoint_left.mp h hi))
      have := card_le_card small
      rw [card_singleton] at this
      exact False.elim (nn.not_ge this)
    exact ⟨z,zk,x,sub hx,fun e => hz (e.symm ▸ hx),ho,
      eq.trans (Subset.antisymm (insert_subset zk sub) hs)⟩
  apply cov _ hk _ nn
  intro i hi
  exact (mem_insert.mp (hs hi)).resolve_left (fun e => zk (e ▸ hi))

private theorem comb_data {X Y Z W : ℝ} {t : Fin n} (hg : 0 < g)
    (nd : [a,x,y,z,t].Nodup) (all : ({t,z,y,x} : Clade n) = rest a)
    (hX : 5*g ≤ X) (hY : 5*g ≤ Y) (hZ : 4*g ≤ Z) (hW : 3*g ≤ W)
    (seen : ∀ i ≠ a, observed E a i)
    (xy : observed E x y) (xz : observed E x z) (yt : observed E y t) :
    ∃ T : Tree n a, T.Valid g ∧ anchorCover E T ∧ {z,y,x} ∈ T.clades ∧
      T.distance a x = X ∧ T.distance a y = Y ∧ T.distance a z = Z ∧ T.distance a t = W ∧
      T.distance x y = X+Y-8*g ∧ T.distance x z = X+Z-6*g ∧ T.distance y t = Y+W-4*g := by
  simp at nd
  obtain ⟨P,q⟩ := quartetExists (a := a) (x := x) (y := y) (z := z)
    (b := 3*g) (X := X) (Y := Y) (Z := Z)
    (by simp; grind) hg (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨T,f,root,tip,sub,prior⟩ := q.frame.addLeaf (r := t) (b := 2*g) (t := W)
    hg (by simp; grind) (by grind) (by linarith) (by linarith) (by linarith [q.root])
  have hv := f
  rw [all] at hv
  have hx := sub (q.frame.tip x (by simp))
  have hy := sub (q.frame.tip y (by simp))
  have hz := sub (q.frame.tip z (by simp))
  have c1 : Covered E T {x} := by
    intro B _ k nn
    exact False.elim (nn.not_ge (by simpa using card_le_card k))
  obtain ⟨c2,l2⟩ := joinLeaf f hx (sub q.pair) (by simp; grind) (mem_singleton_self _)
    (observed_comm.mp xy) c1
  obtain ⟨c3,l3⟩ := joinLeaf f (sub q.pair) (sub q.frame.root) (by simp; grind)
    (by simp) (observed_comm.mp xz) c2
  obtain ⟨c4,l4⟩ := joinLeaf f (sub q.frame.root) f.root (by simp; grind)
    (by simp) (observed_comm.mp yt) c3
  refine ⟨T,hv.valid hg,⟨seen,fun C hc => c4 _ hc (f.inside _ hc).2⟩,sub q.frame.root,?_⟩
  have dx := (prior _ (q.frame.tip x (by simp))).trans q.ux
  have dy := (prior _ (q.frame.tip y (by simp))).trans q.uy
  have dz := (prior _ (q.frame.tip z (by simp))).trans q.uz
  have db := (prior _ q.frame.root).trans q.root
  have dc := (prior _ q.pair).trans q.cross
  rw [T.lca_comm] at l2 l3 l4
  obtain ⟨⟨ax,ay,az,at'⟩,⟨exy,exz,_⟩,⟨_,eyt⟩,_⟩ := nd
  simp [Tree.distance,ax,ay,az,at',Ne.symm ax,Ne.symm ay,Ne.symm az,Ne.symm at',
    exy,exz,eyt,l2,l3,l4,dx,dy,dz,tip,db,dc,root]
  constructor <;> first | ring1 | constructor <;> ring1

private def seven : Mask 5 := {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4)}

private theorem seven_noise {A B : Tree 5 0} {t : ℝ}
    (ax : |A.distance 0 1 - B.distance 0 1| ≤ t)
    (ay : |A.distance 0 2 - B.distance 0 2| ≤ t)
    (az : |A.distance 0 3 - B.distance 0 3| ≤ t)
    (aw : |A.distance 0 4 - B.distance 0 4| ≤ t)
    (xy : |A.distance 1 2 - B.distance 1 2| ≤ t)
    (xz : |A.distance 1 3 - B.distance 1 3| ≤ t)
    (yw : |A.distance 2 4 - B.distance 2 4| ≤ t) :
    noise seven A.distance B.distance t := by
  have test : ∀ i j, (i,j) ∈ seven → |A.distance i j - B.distance i j| ≤ t := by
    intro i j mem
    simp [seven] at mem
    rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals assumption
  intro i j _ o
  rcases o with h|h
  · exact test i j h
  · rw [A.distance_symm,B.distance_symm]
    exact test j i h

theorem sparseAmbiguity (g : ℝ) (hg : 0 < g) :
    ∃ (E : Mask 5) (T U : Tree 5 0), E.card = 7 ∧ T.Valid g ∧ U.Valid g ∧
      anchorCover E T ∧ anchorCover E U ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (2*(g/3)) := by
  have seen : ∀ i : Fin 5, i ≠ 0 → observed seven 0 i := by
    intro i hi; fin_cases i <;> simp [seven,observed] at hi ⊢
  obtain ⟨A,p,c,k,ax,ay,az,at',xy,xz,yt⟩ :=
    comb_data (a := 0) (x := 1) (y := 2) (z := 3) (t := 4)
      (X := 7*g) (Y := 7*g) (Z := 7*g) (W := 7*g) hg (by decide) (by decide)
      (by linarith) (by linarith) (by linarith) (by linarith) seen
      (by simp [seven,observed]) (by simp [seven,observed]) (by simp [seven,observed])
  obtain ⟨B,q,d,l,by',bx,bt,bz,yx,yt',xz'⟩ :=
    comb_data (a := 0) (x := 2) (y := 1) (z := 4) (t := 3)
      (X := 23*g/3) (Y := 19*g/3) (Z := 23*g/3) (W := 19*g/3) hg (by decide) (by decide)
      (by linarith) (by linarith) (by linarith) (by linarith) seen
      (by simp [seven,observed]) (by simp [seven,observed]) (by simp [seven,observed])
  refine ⟨seven,A,B,by decide,p,q,c,d,?_,?_⟩
  · intro h
    have kh : ({3,2,1} : Clade 5) ∈ B.clades := h ▸ k
    exact (by decide : ¬ (({3,2,1} : Clade 5) ⊆ {4,1,2} ∨ ({4,1,2} : Clade 5) ⊆ {3,2,1}))
      (q.nested kh l (x := 1) (by decide) (by decide))
  · rw [B.distance_symm] at yx
    apply seven_noise
    all_goals rw [abs_le]; constructor <;> linarith

theorem uncoveredAmbiguity (g : ℝ) (hg : 0 < g) :
    ∃ (E : Mask 5) (T U : Tree 5 0), E.card = 7 ∧ T.Valid g ∧ U.Valid g ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (2*(g/6)) := by
  have seen : ∀ i : Fin 5, i ≠ 0 → observed seven 0 i := by
    intro i hi; fin_cases i <;> simp [seven,observed] at hi ⊢
  obtain ⟨A,p,c,k,ax,ay,az,at',xy,xz,yt⟩ :=
    comb_data (a := 0) (x := 1) (y := 2) (z := 3) (t := 4)
      (X := 17*g/3) (Y := 5*g) (Z := 7*g) (W := 7*g) hg (by decide) (by decide)
      (by linarith) (by linarith) (by linarith) (by linarith) seen
      (by simp [seven,observed]) (by simp [seven,observed]) (by simp [seven,observed])
  have nd : [(0 : Fin 5),3,4,1].Nodup := by decide
  have pos : 0 < 4*g/3 := by linarith
  obtain ⟨P,q⟩ := quartetExists (b := 5*g/2) (X := 20*g/3) (Y := 22*g/3) (Z := 4*g)
    nd pos (by linarith) (by linarith) (by linarith) (by linarith)
  let B := graft P 1 2 (4*g/3)
  have f : Frame B (rest 0) (4*g/3) := by
    have he : insert (2 : Fin 5) {1,4,3} = rest 0 := by decide
    rw [← he]
    exact q.frame.graft_frame pos (by decide) (by decide) (by decide)
  have v := f.valid pos
  have w : B.Valid g := by
    refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,?_⟩
    intro C hc H hh ss
    exact ⟨(v.depth hc hh ss).1,fun nn => by linarith [(v.depth hc hh ss).2 nn]⟩
  have l : ({4,3} : Clade 5) ∈ B.clades := by
    simpa [inflate,B] using Frame.inflate_mem (g := 4*g/3) 1 2 q.pair
  refine ⟨seven,A,B,by decide,p,w,c,?_,?_,?_⟩
  · intro cover
    obtain ⟨i,hi,j,hj,ne,o,_⟩ := cover.2 _ l (by decide)
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [observed,seven] at o ne
  · intro h
    have kh : ({3,2,1} : Clade 5) ∈ B.clades := h ▸ k
    exact (by decide : ¬ (({3,2,1} : Clade 5) ⊆ {4,3} ∨ ({4,3} : Clade 5) ⊆ {3,2,1}))
      (w.nested kh l (x := 3) (by decide) (by decide))
  · obtain ⟨_,p3,p4,p1,_,p31,p41⟩ := q.info nd
    have ext : Extends P B {1,4,3} 1 2 (4*g/3) :=
      q.frame.graft_metric pos (by decide) (by decide) (by decide)
    have p13 := (P.distance_symm 1 3).trans p31
    have p14 := (P.distance_symm 1 4).trans p41
    have pii : P.distance 1 1 = 0 := by simp [Tree.distance]
    apply seven_noise
    all_goals
      rw [ext _ (by decide) _ (by decide) (by decide),abs_le]
      norm_num [extra,collapse,p3,p4,p1,p13,p14,pii]
      constructor <;> linarith

end IncompleteDistance
