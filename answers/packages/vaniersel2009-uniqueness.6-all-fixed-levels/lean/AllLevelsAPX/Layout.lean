module

public import AllLevelsAPX.Density
public import AllLevelsAPX.Repair

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def undense (T : Finset Triple) (i : ℕ) :=
  if h : ∃ t ∈ support T, dense T t = i then h.choose else 0

def owner (k : ℕ) (T : Finset Triple) (i : ℕ) :=
  let a := slot k (undense T i)
  if a < (markerSides k).length then a else 0

def priorityOf (T : Finset Triple) (r : ℕ → ℕ) (i : ℕ) := r (undense T i / 3)

variable {k i t j x g z n : ℕ} {T : Finset Triple} {D : Digraph} {N : Network}
  {e b : Bool} {r : ℕ → ℕ}

theorem undense_dense (hi : i ∈ support T) : undense T (dense T i) = i := by
  have found : ∃ t ∈ support T, dense T t = dense T i := ⟨_, hi, rfl⟩
  rw [undense, dite_eq_left found]
  exact dense_inj found.choose_spec.1 hi found.choose_spec.2

theorem owner_of (ht : t ∈ support T) (hi : i < (markerSides k).length)
    (eq : slot k t = i) : owner k T (dense T t) = i := by
  simp only [owner, undense_dense ht, eq, ite_eq_left hi]

theorem assignment (hk : 1 ≤ k) (all : Active k) (ok : D.valid) (sub : cells k D e b ⊆ T) :
    Assignment k (support T).card (owner k T) := by
  constructor
  · intro i _
    unfold owner
    have positive := (slots hk).1
    dsimp
    split <;> omega
  · let u := (arcAt D.A 0).1
    let v := (arcAt D.A 0).2
    let s := anchor b 0
    have h : 0 < D.A.length := List.length_pos_iff.mpr ok.1
    have inc : guards k 0 (masterX s) (vertex u) ⊆ T := by
      intro a ha
      exact sub (mem_biUnion.mpr ⟨0,mem_range.mpr h,mem_insert_of_mem
        ((local_arms k 0 s u v e).1 ha)⟩)
    intro j hj
    have ht := support_stamp all inc hj
    exact ⟨_, dense_valid ht, owner_of ht hj
      (slot_stamp _ (masterX_slot k s) (vertex_slot k u) j)⟩

theorem hit_guard (all : Active k) (hx : slot k x = slotX k) (hz : slot k z = slotZ k)
    (A : Arrangement k (support T).card (owner k T) r N)
    (sub : guards k g x z ⊆ T) :
    ∀ a ∈ guards k g x z, accepts N T a := by
  intro a ha
  rw [guard_image] at ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨m1,m2,m3,proper⟩ := marker_profile hp
  have hit := (mem_filter.mp hp).2
  have eq : p = query p.1 p.2.1 p.2.2 := by
    simp [query, min_eq_left proper.1.le, max_eq_right proper.1.le]
  rw [eq, display_query] at hit
  obtain ⟨S,sw,w,hw,wa,wb,wc⟩ := hit
  obtain ⟨R,sr,proj⟩ := A.projects S sw
  obtain ⟨v,hv,h⟩ := proj w hw ⟨_,m1,_,m2,proper.1.ne,wa,wb⟩
  have same (j : ℕ) (hj : j < (markerSides k).length) :
      reaches R v (N.leaf (dense T (stamp k g x z j))) ↔ reaches S w ((frame k).leaf j) := by
    have ht := support_stamp all sub hj
    rw [h _ (dense_valid ht), owner_of ht hj (slot_stamp g hx hz j)]
  unfold accepts
  rw [eq, rename_query]
  rw [rename_query, display_query]
  exact ⟨R,sr,v,hv,(same _ m1).mpr wa,(same _ m2).mpr wb,fun j => wc ((same _ m3).mp j)⟩

theorem Rail.path {p q : ℕ} (path : Rail N p q) : N.toGraph.anc p q :=
  Relation.ReflTransGen.mono (r := fun u v => N.toGraph.rel u v ∧ N.toGraph.indeg v = 1)
    (fun _ _ h => h.1) _ _ path

theorem Rail.on_switch {p q : ℕ} {S : Arcs} (path : Rail N p q) (rt : rooted N.toGraph)
    (sw : Switching N S) : reaches S p q := by
  induction path with
  | refl => exact .refl
  | @tail u v _ arc ih =>
    have ne : v ≠ N.root := by
      intro eq
      have deg := arc.2
      rw [eq, rt.2.1] at deg
      contradiction
    obtain ⟨w,h⟩ := sw.parent (rt.2.2.2.1 _ arc.1).2 ne
    exact ih.tail (by rwa [only_source arc.2 (sw.edge h) arc.1] at h)

theorem Arrangement.read {f : ℕ → ℕ} (A : Arrangement k n f r N)
    (rt : rooted N.toGraph) (hi : i < n) (hj : j < n) (hx : x < n)
    (fi : f i = slotZ k) (fj : f j = slotZ k) (fx : f x = slotX k) (ne : r i ≠ r j) :
    displayed N (query x j i) ↔ r i < r j := by
  obtain ⟨P⟩ := A.exit i hi x hx fi fx
  obtain ⟨Q⟩ := A.exit j hj x hx fj fx
  rw [display_query]
  constructor
  · rintro ⟨R,sw,w,_,wx,wj,wi⟩
    by_contra! h
    have path := (A.serial j hj i hi x hx fj fi fx (h.lt_of_ne ne.symm)).1
    exact wi (((Q.up_switch sw wj wx).trans (path.on_switch rt sw)).trans (P.on_switch rt sw))
  · intro h
    obtain ⟨path,distinct⟩ := A.serial i hi j hj x hx fi fj fx h
    obtain ⟨S,sw,enters⟩ := A.enters
    have reach := enters j hj x hx fj fx
    exact ⟨S,sw,_,Q.tail,reach,Q.on_switch rt sw,fun back =>
      distinct (anc_unique rt path.path (P.greatest (sw.path back) (sw.path reach)))⟩

end AllLevelsAPX
