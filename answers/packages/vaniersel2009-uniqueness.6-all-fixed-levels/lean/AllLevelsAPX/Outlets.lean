module

public import AllLevelsAPX.Paths
public import AllLevelsAPX.Regions

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def component (g : Graph) (B : Finset ℕ) (q : ℕ) : Finset ℕ :=
  g.V.filter (Relation.ReflTransGen (exterior g B) q)

variable {N : Network} {B : Finset ℕ} {k n x y v w p q z u a b : ℕ}

structure FullBlock (N : Network) (B : Finset ℕ) (n k : ℕ) : Prop where
  valid : Valid N n k
  blob : maximalBlob N B
  cap : (inside N.toGraph B).card + 1 = B.card + k

structure Outlet (N : Network) (B : Finset ℕ) (p q : ℕ) : Prop where
  inB : p ∈ B
  outB : q ∉ B
  arc : N.toGraph.rel p q
  parent : ∃ u, (u,p) ∈ inside N.toGraph B

theorem Outlet.first (e : Outlet N B p q) (rt : rooted N.toGraph) :
    q ∈ component N.toGraph B q := mem_filter.mpr ⟨(rt.2.2.2.1 _ e.arc).2, .refl⟩

theorem Outlet.external (e : Outlet N B p q) (hi : u ∈ component N.toGraph B q) : u ∉ B := by
  have path := (mem_filter.mp hi).2
  rcases path.cases_tail with eq | ⟨_, _, h⟩
  · rw [eq]; exact e.outB
  · exact h.2.2.2.1

theorem FullBlock.contact (F : FullBlock N B n k) (e : Outlet N B p q)
    (hi : u ∈ component N.toGraph B q) (near : adj N.toGraph u v) (member : v ∈ B) :
    p = v :=
  same_contact F.blob (F.valid.1.2.2.2.1 _ e.arc).2 e.outB (mem_filter.mp hi).2
    e.inB member (Or.inr e.arc) near

theorem FullBlock.closed (F : FullBlock N B n k) (e : Outlet N B p q)
    (edge : N.toGraph.rel u v) (hi : u ∈ component N.toGraph B q) :
    v ∈ component N.toGraph B q := by
  have hu := e.external hi
  have hv : v ∉ B := by
    intro mem
    have eq := F.contact e hi (Or.inl edge) mem
    subst v
    obtain ⟨_, inn⟩ := e.parent
    exact hu (inside_mem.mp (saturated_parent F.valid F.blob.1 F.cap inn edge)).2.1
  obtain ⟨ui, vi⟩ := F.valid.1.2.2.2.1 _ edge
  exact mem_filter.mpr ⟨vi, (mem_filter.mp hi).2.tail ⟨ui,hu,vi,hv,Or.inl edge⟩⟩

theorem FullBlock.descendants (F : FullBlock N B n k) (e : Outlet N B p q)
    (hi : u ∈ component N.toGraph B q) (path : N.toGraph.anc u v) :
    v ∈ component N.toGraph B q := by
  induction path with
  | refl => exact hi
  | tail _ h ih => exact F.closed e h ih

theorem FullBlock.enters (F : FullBlock N B n k) (e : Outlet N B p q)
    (edge : N.toGraph.rel u v) (hu : u ∉ component N.toGraph B q)
    (hv : v ∈ component N.toGraph B q) : u = p := by
  by_cases member : u ∈ B
  · exact (F.contact e hv (Or.inr edge) member).symm
  obtain ⟨ui, vi⟩ := F.valid.1.2.2.2.1 _ edge
  exact False.elim (hu (mem_filter.mpr ⟨ui, (mem_filter.mp hv).2.tail
    ⟨vi, e.external hv, ui, member, Or.inr edge⟩⟩))

theorem FullBlock.cross (F : FullBlock N B n k) (e : Outlet N B p q)
    (hu : u ∈ B) (path : N.toGraph.anc u v)
    (hv : v ∈ component N.toGraph B q) : N.toGraph.anc u p := by
  induction path with
  | refl => exact False.elim (e.external hv hu)
  | @tail w _ h edge ih =>
    by_cases hw : w ∈ component N.toGraph B q
    · exact ih hw
    · rwa [← F.enters e edge hw hv]

theorem FullBlock.region (F : FullBlock N B n k) (e : Outlet N B p q)
    (dest : N.toGraph.anc q (N.leaf a))
    (endB : v ∈ B) (down : N.toGraph.anc v (N.leaf x))
    (above : N.toGraph.anc p v) (ne : p ≠ v) :
    Nonempty (Region N p a x) := by
  let U := component N.toGraph B q
  have no : p ∉ U := fun hp => e.external hp e.inB
  have root : N.root ∉ U := fun h => no (F.descendants e h
    (F.valid.1.2.2.2.2.1 _ (F.blob.1.2.1 e.inB)))
  have away : N.leaf x ∉ U := fun h =>
    ne (anc_unique F.valid.1 above (F.cross e endB down h))
  exact ⟨⟨U, filter_subset .., F.blob.1.2.1 e.inB, no, root,
    F.descendants e (e.first F.valid.1) dest, away, fun _ _ => F.closed e,
    fun _ _ => F.enters e⟩⟩

end AllLevelsAPX
