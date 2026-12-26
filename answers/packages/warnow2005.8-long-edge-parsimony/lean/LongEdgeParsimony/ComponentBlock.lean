module
public import LongEdgeParsimony.ComponentLift

@[expose] public section
namespace LongEdgeParsimonyProof
open LongEdgeParsimony Finset Relation

namespace Decomposition

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
  {T : LongEdgeParsimony.BinaryTree V} {D : V → Bits b} {w : Fin b → ℕ}
  {I J K : Finset (Fin b)} {x y z : Bits b}

variable {i j k : Fin b} {r g v u : V}

def Block (D : V → Bits b) (T : LongEdgeParsimony.BinaryTree V) (I : Finset (Fin b)) :=
  ∃ i, ∀ j, j ∈ I ↔ ReflTransGen (Incompatible D T) i j

lemma reverse_path (h : ReflTransGen (Incompatible D T) i j) :
    ReflTransGen (Incompatible D T) j i := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact .head ⟨Ne.symm edge.1,fun a c => mirror (edge.2 c a)⟩ ih

lemma Block.rooted (h : Block D T I) (hi : i ∈ I) :
    ∀ j, j ∈ I ↔ ReflTransGen (Incompatible D T) i j := by
  obtain ⟨k,m⟩ := h
  have a := (m i).mp hi
  exact fun j => (m j).trans ⟨fun p => (reverse_path a).trans p,fun p => a.trans p⟩

lemma Block.nonempty (h : Block D T I) : I.Nonempty := by
  obtain ⟨k,m⟩ := h
  exact ⟨k,(m k).mpr .refl⟩

lemma Block.sep (hi : Block D T I) (hj : Block D T J) (h : I ≠ J) : Disjoint I J := by
  rw [disjoint_left]
  intro k a c
  exact h (Finset.ext fun l => (hi.rooted a l).trans (hj.rooted c l).symm)

noncomputable def away (D : V → Bits b) (T : LongEdgeParsimony.BinaryTree V)
    (r : V) (i : Fin b) := Side D T i (!D r i)

lemma away_iff : u ∈ away D T r i ↔ u ∈ Leaves T ∧ D u i ≠ D r i := by
  simp [away,Side,Bool.eq_not_iff]

lemma root_values (hr : r ∈ Leaves T) (ns : ¬ away D T r j ⊆ away D T r i)
    (a : Bool) : PatternsOn D T j i a (D r i) := by
  by_cases h : a = D r j
  · exact ⟨r,hr,h.symm,rfl⟩
  obtain ⟨v,hv,ne⟩ := Finset.not_subset.mp ns
  obtain ⟨m,e⟩ := away_iff.mp hv
  exact ⟨v,m,same_bool e h,Classical.byContradiction fun d => ne (away_iff.mpr ⟨m,d⟩)⟩

lemma constant_on (hr : r ∈ Leaves T) (ne : i ≠ j) (h : ¬ Incompatible D T i j)
    (ns : ¬ away D T r j ⊆ away D T r i)
    (hu : u ∈ away D T r i) (hv : v ∈ away D T r i) : D u j = D v j := by
  obtain ⟨mu,eu⟩ := away_iff.mp hu
  obtain ⟨mv,ev⟩ := away_iff.mp hv
  by_contra bad
  apply h
  refine ⟨ne,?_⟩
  intro a c
  by_cases ha : a = D r i
  · rw [ha]; exact mirror (root_values hr ns c)
  by_cases hc : D u j = c
  · exact ⟨u,mu,same_bool eu ha,hc⟩
  exact ⟨v,mv,same_bool ev ha,same_bool (Ne.symm bad) (Ne.symm hc)⟩

noncomputable def size (D : V → Bits b) (T : LongEdgeParsimony.BinaryTree V)
    (r : V) (I : Finset (Fin b)) := I.sup fun i => (away D T r i).card

lemma no_subset (hi : Block D T I) (hj : Block D T J) (d : Disjoint I J)
    (hd : Different D T) (hr : r ∈ Leaves T) (small : size D T r I ≤ size D T r J)
    (m : i ∈ I) (n : j ∈ J) : ¬ away D T r j ⊆ away D T r i := by
  intro sub
  have all (k) (hk : ReflTransGen (Incompatible D T) j k) :
      away D T r k ⊆ away D T r i := by
    induction hk with
    | refl => exact sub
    | @tail l a p e ih =>
      have ma := (hj.rooted n a).mpr (p.tail e)
      have outside := disjoint_right.mp d ma
      by_contra ns
      obtain ⟨u,mu,u₁,u₂⟩ := e.2 (!D r l) true
      obtain ⟨v,mv,v₁,v₂⟩ := e.2 (!D r l) false
      have hu : u ∈ away D T r l := mem_filter.mpr ⟨mu,u₁⟩
      have hv : v ∈ away D T r l := mem_filter.mpr ⟨mv,v₁⟩
      have := constant_on hr (show i ≠ a by rintro rfl; contradiction)
        (fun edge => outside ((hi.rooted m a).mpr (.single edge))) ns (ih hu) (ih hv)
      simp [u₂,v₂] at this
  obtain ⟨a,ma,eq⟩ := J.exists_mem_eq_sup hj.nonempty (fun l => (away D T r l).card)
  have ne : a ≠ i := by rintro rfl; exact disjoint_left.mp d m ma
  have lt : (away D T r a).card < (away D T r i).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨all a ((hj.rooted n a).mp ma),side_ne hd ne _ _⟩)
  have low : (away D T r i).card ≤ size D T r I := le_sup (f := fun l => (away D T r l).card) m
  exact (not_lt.mpr ((low.trans small).trans_eq eq)) lt

lemma propagate (hi : Block D T I) (hr : r ∈ Leaves T) (n : j ∉ I)
    (free : ∀ i ∈ I, ¬ away D T r j ⊆ away D T r i)
    (m : i ∈ I) (hv : v ∈ away D T r i) (mk : k ∈ I) (hu : u ∈ away D T r k) :
    D u j = D v j := by
  have step {l : Fin b} (ml : l ∈ I) {z y : V} (mz : z ∈ away D T r l)
      (my : y ∈ away D T r l) : D z j = D y j :=
    constant_on hr (by rintro rfl; contradiction)
      (fun e => n ((hi.rooted ml j).mpr (.single e))) (free l ml) mz my
  have path := (hi.rooted m k).mp mk
  clear mk
  induction path generalizing u with
  | refl => exact step m hu hv
  | @tail l a p e ih =>
    obtain ⟨z,hz,z₁,z₂⟩ := e.2 (!D r l) (!D r a)
    have zl : z ∈ away D T r l := mem_filter.mpr ⟨hz,z₁⟩
    have za : z ∈ away D T r a := mem_filter.mpr ⟨hz,z₂⟩
    exact (step ((hi.rooted m a).mpr (p.tail e)) hu za).trans (ih zl)

end Decomposition
end LongEdgeParsimonyProof
