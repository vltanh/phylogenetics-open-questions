module
public import CherryDeficit.Donors
@[expose] public noncomputable section
namespace CherryDeficit
open List

namespace Plan

variable {X : Finset ℕ} {F : Finset Edge} (p : Plan X F) {x y : ℕ}

def pos (u v : ℕ) := (p.cap u).length + (p.ordinary u).idxOf v

theorem ord_mem (m : y ∈ X) (a : x ∈ p.don y) : y ∈ p.ordinary x :=
  mem_filter.mpr ⟨mem_reverse.mpr (p.mem.mpr m),decide_eq_true a⟩

theorem spot (m : y ∈ X) (a : x ∈ p.don y) : (p.diagram.slots x)[p.pos x y]? = some y := by
  unfold diagram pos
  simp only [getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact getElem?_idxOf (p.ord_mem m a)

theorem decreasing {z} (a : x ∈ p.don y) (mz : z ∈ X)
    (b : x ∈ p.don z) (lt : p.o.idxOf y < p.o.idxOf z) : p.pos x z < p.pos x y := by
  have sub := (pair_from_ord lt (p.mem.mpr mz)).reverse.filter (fun v => decide (x ∈ p.don v))
  have t : [z,y] <+ p.ordinary x := by simpa [ordinary,a,b] using sub
  have d : (p.ordinary x).Nodup := (nodup_reverse.mpr p.nod).filter _
  exact Nat.add_lt_add_left (ord_from_pair t (nodup_iff_count_le_one.mp d y)) _

theorem realizes (my : y ∈ X) (a : x ∈ p.don y) :
    ∃ t, DiagramDisplays p.diagram t ∧ edge x y ∈ cherries t := by
  obtain ⟨mx,lt⟩ := p.before y my x a
  have nr : y ≠ p.r := by intro e;rw [e,head_rank p.hd] at lt;omega
  apply cherry_switch p.valid p.hd (p.mem.mpr mx) (p.spot my a)
  intro z m r _
  by_cases s : z = p.s
  · subst z
    refine ⟨p.r,p.mr,nr.symm,0,by simp [diagram,cap],?_⟩
    intro e
    subst x
    simp [pos,cap]
  have mz := p.mem.mp m
  by_cases q : ∃ u ∈ p.don z, u ≠ x ∧ u ≠ y
  · obtain ⟨u,mu,n,b⟩ := q
    exact ⟨u,p.mem.mpr (p.before z mz u mu).1,b,_,p.spot mz mu,fun eq => (n eq).elim⟩
  have sub : p.don z ⊆ {x,y} := by
    intro u mu
    by_cases e : u = x
    · simp [e]
    have : u = y := by_contra fun n => q ⟨u,mu,e,n⟩
    simp [this]
  have eq := Finset.eq_of_subset_of_card_le sub
    ((Finset.card_le_two).trans (by simp [p.size z mz,r,s]))
  have b : x ∈ p.don z := by simp [eq]
  have c : y ∈ p.don z := by simp [eq]
  refine ⟨x,p.mem.mpr mx,?_,_,p.spot mz b,fun _ =>
    p.decreasing a mz b (p.before z mz _ c).2⟩
  intro e;subst x;omega

end Plan

theorem cherry_criterion {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) : Covered X F ↔ Degenerate X F := by
  refine ⟨sparse hn,fun g => ?_⟩
  obtain ⟨p⟩ := plan_exists hn g
  obtain ⟨N,h,b⟩ := expand hn p.valid
  refine ⟨N,h,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨lt,mx,my⟩ := hF _ m
  change x < y at lt
  have eq : edge x y = (x,y) := by simp [edge,lt.le]
  have w : ∃ t, DiagramDisplays p.diagram t ∧ edge x y ∈ cherries t := by
    rcases lt_trichotomy (p.o.idxOf x) (p.o.idxOf y) with q|q|q
    · exact p.realizes my (p.has y my _ mx (by rw [edge_swap,eq];exact m) q)
    · exact (lt.ne ((idxOf_inj (p.mem.mpr mx)).mp q)).elim
    rw [edge_swap]
    exact p.realizes mx (p.has x mx _ my (by rw [eq];exact m) q)
  obtain ⟨t,j,c⟩ := w
  exact ⟨t,(b _).mp j,eq ▸ c⟩

end CherryDeficit
