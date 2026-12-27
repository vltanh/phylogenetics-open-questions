module

public import IncompleteDistance.Extend

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {U : Tree n a} {S : Clade n} {E : Mask n} {ε : ℝ} {g : ℝ} {x y z r : Fin n}

theorem leafFrame (a x : Fin n) (ne : x ≠ a) (t g : ℝ) (ht : g ≤ t) :
    ∃ T : Tree n a, Frame T {x} g ∧ T.height {x} = t := by
  refine ⟨⟨{{x}},fun _ => t⟩,?_,rfl⟩
  constructor <;> simp [Ne.symm ne,ht]

namespace Frame

theorem addLeaf (f : Frame T S g) (hg : 0 < g) (hr : r ∉ S) (ha : r ≠ a)
    {b t : ℝ} (hb : g ≤ b) (ht : b + g ≤ t) (hi : b + g ≤ T.height S) :
    ∃ U : Tree n a, Frame U (insert r S) g ∧ U.height (insert r S) = b ∧
      U.height {r} = t ∧ T.clades ⊆ U.clades ∧ ∀ C ∈ T.clades, U.height C = T.height C := by
  have k := f.above_frame hg hr ha
  let U : Tree n a := ⟨(above T S r g).clades,fun C =>
    if C = insert r S then b else if C = {r} then t else T.height C⟩
  have e (C : Clade n) (hc : C ∈ T.clades) : U.height C = T.height C := by
    have h := f.fresh hr hc
    simp [U,show C ≠ insert r S from fun j => h (by rw [j]; simp),
      show C ≠ {r} from fun j => h (by rw [j]; simp)]
  have new : U.height {r} = t := by
    obtain ⟨i,hh⟩ := (f.inside _ f.root).1
    have ir := f.orig hr f.root hh
    have h : ({r} : Clade n) ≠ insert r S := by
      intro z
      have h' : i ∈ ({r} : Clade n) := z.symm ▸ (mem_insert_of_mem hh : i ∈ insert r S)
      exact ir (mem_singleton.mp h')
    simp [U,h]
  have root : U.height (insert r S) = b := by simp [U]
  refine ⟨U,?_,root,new,fun _ h => ((f.above_recovers hr _).mp h).2,e⟩
  refine ⟨k.away,k.root,k.tip,k.inside,k.nested,k.split,?_,?_⟩
  · intro B hb'
    rcases (above_mem (g := g)).mp hb' with rfl|rfl|h
    · exact root.symm ▸ hb
    · rw [new]; linarith
    · rw [e _ h]; exact f.pos _ h
  intro B hb' K hk ss
  rcases (above_mem (g := g)).mp hk with rfl|rfl|k'
  · rw [root]
    rcases (above_mem (g := g)).mp hb' with rfl|rfl|h
    · exact False.elim (ss.2 Subset.rfl)
    · rw [new]; exact ht
    rw [e _ h]
    by_cases eq : S ⊆ B
    · rwa [Subset.antisymm (f.inside _ h).2 eq]
    linarith [f.gap B h S f.root ⟨(f.inside _ h).2,eq⟩]
  · have h := card_lt_card ss
    rw [card_singleton] at h
    exact False.elim ((not_le.mpr h) (card_pos.mpr (k.inside _ hb').1))
  rcases (above_mem (g := g)).mp hb' with rfl|rfl|h
  · exact False.elim (f.fresh hr k' (ss.1 (mem_insert_self _ _)))
  · exact False.elim (f.fresh hr k' (ss.1 (mem_singleton_self _)))
  rw [e _ k',e _ h]
  exact f.gap _ h _ k' ss

end Frame

structure Quartet (T : Tree n a) (x y z : Fin n) (g b X Y Z : ℝ) : Prop where
  frame : Frame T {z,y,x} g
  root : T.height {z,y,x} = b
  pair : {y,x} ∈ T.clades
  cross : T.height {y,x} = b + g
  ux : T.height {x} = X
  uy : T.height {y} = Y
  uz : T.height {z} = Z

theorem quartetExists (nd : [a,x,y,z].Nodup) (hg : 0 < g) {b X Y Z : ℝ}
    (hb : g ≤ b) (hX : b+2*g ≤ X) (hY : b+2*g ≤ Y) (hZ : b+g ≤ Z) :
    ∃ T : Tree n a, Quartet T x y z g b X Y Z := by
  simp at nd
  obtain ⟨⟨ax,ay,az⟩,⟨xy,xz⟩,yz⟩ := nd
  obtain ⟨A,k,ha⟩ := leafFrame a x (Ne.symm ax) X g (by linarith)
  obtain ⟨B,l,he,hh,hsub,hprev⟩ := k.addLeaf (r := y) (b := b+g) (t := Y) hg
    (by simp [Ne.symm xy]) (Ne.symm ay) (by linarith) (by linarith) (by linarith)
  obtain ⟨V,v,hv,hw,hs,hpr⟩ := l.addLeaf (r := z) (b := b) (t := Z) hg
    (by simp [Ne.symm yz,Ne.symm xz]) (Ne.symm az) hb hZ (by linarith)
  exact ⟨V,v,hv,hs l.root,(hpr _ l.root).trans he,
    (hpr _ (hsub k.root)).trans ((hprev _ k.root).trans ha),
    (hpr _ (l.tip y (by simp))).trans hh,hw⟩

theorem Quartet.info {b X Y Z : ℝ} (q : Quartet T x y z g b X Y Z)
    (nd : [a,x,y,z].Nodup) :
    T.lca x y = {y,x} ∧ T.distance a x = X ∧ T.distance a y = Y ∧ T.distance a z = Z ∧
      T.distance x y = X + Y - 2*(b+g) ∧ T.distance x z = X + Z - 2*b ∧
      T.distance y z = Y + Z - 2*b := by
  simp at nd
  obtain ⟨⟨ax,ay,az⟩,⟨xy,xz⟩,yz⟩ := nd
  have f := q.frame
  have pair : T.lca x y = {y,x} := by
    have h := f.lcaSpan (f.tip y (by simp)) (f.tip x (by simp)) (by simpa using q.pair)
      (by simp [Ne.symm xy]) (mem_singleton_self y) (mem_singleton_self x)
    simpa [T.lca_comm x y] using h
  have h (i : Fin n) (hi : i ∈ ({y,x} : Clade n)) : T.lca i z = {z,y,x} := by
    rw [T.lca_comm i z]
    have he : ({z} : Clade n) ∪ {y,x} = {z,y,x} := by ext i; simp; tauto
    rw [← he]
    exact f.lcaSpan (f.tip z (by simp)) q.pair (by rw [he]; exact f.root)
      (by simp [Ne.symm xz,Ne.symm yz]) (mem_singleton_self z) hi
  simp [pair,Tree.distance,ax,ay,az,Ne.symm ax,Ne.symm ay,Ne.symm az,xy,xz,yz,
    h x (by simp),h y (by simp),q.ux,q.uy,q.uz,q.root,q.cross]

end IncompleteDistance
