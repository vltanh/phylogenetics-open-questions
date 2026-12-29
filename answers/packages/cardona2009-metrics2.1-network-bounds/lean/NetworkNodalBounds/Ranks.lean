module

public import NetworkNodalBounds.Decoded

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Plan
variable {n : ℕ} (p : Plan n) {x y z : p.Port} {i j : Fin n}

def earlier (i j : Fin n) :=
  p.val.born i < p.val.born j ∨ p.val.born i = p.val.born j ∧ i < j

def initial (s : Finset (Fin n)) (i : Fin n) := s.filter fun j => p.earlier j i

def rank (s : Finset (Fin n)) (i : Fin n) := (p.initial s i).card

theorem trans {k : Fin n} (h : p.earlier i j) (g : p.earlier j k) :
    p.earlier i k := by
  unfold earlier at *
  omega

theorem rank_lt {s : Finset (Fin n)} (hi : i ∈ s) (h : p.earlier i j) :
    p.rank s i < p.rank s j := by
  apply card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,p.trans (mem_filter.mp hx).2 h⟩,?_⟩
  intro he
  have hh : p.earlier i i :=
    (mem_filter.mp (he (show i ∈ p.initial s j from mem_filter.mpr ⟨hi,h⟩))).2
  simp [earlier] at hh

theorem rank_inj (s : Finset (Fin n)) : Set.InjOn (p.rank s) ↑s := by
  intro i hi j hj he
  have hn : ¬ p.earlier i j := fun h => (p.rank_lt hi h).ne he
  have hm : ¬ p.earlier j i := fun h => (p.rank_lt hj h).ne he.symm
  unfold earlier at hn hm
  omega

theorem rank_bounded {s : Finset (Fin n)} (hi : i ∈ s) : p.rank s i < s.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro he
  have hh : p.earlier i i := (mem_filter.mp (he hi)).2
  simp [earlier] at hh

theorem rank_sub {s : Finset (Fin n)} (i : Fin n) :
    p.rank s i ≤ p.rank univ i :=
  card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

theorem rank_index (i : Fin n) : p.rank univ i < n := by
  simpa using p.rank_bounded (mem_univ i)

def index (i : Fin n) : Fin n := ⟨_,p.rank_index i⟩

def order : Fin n ≃ Fin n :=
  Equiv.ofBijective p.index ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j e => p.rank_inj _ (mem_univ i) (mem_univ j) (congrArg Fin.val e),rfl⟩)

def passed (x : p.Port) := univ.filter (fun i => (p.val.born i).val < p.tick x)

def credit (s : Finset (Fin n)) (x : p.Port) := (p.passed x).card + (p.rank s (p.line x)-1)

theorem time_pos (x : p.Port) : 0 < p.tick x := by
  rcases x.property with h|h|⟨h,e⟩
  · exact (Nat.pos_of_ne_zero (by have := p.val.root.isLt;omega)).trans_le h.ge
  · exact Nat.zero_lt_of_lt (p.branch_gt h).1
  obtain ⟨i,_,hi,_⟩ := h
  exact (Nat.zero_lt_of_lt (p.property.2.1 _ _ hi)).trans_le e.le

theorem credit_pos (s : Finset (Fin n)) (x : p.Port) : 0 < p.credit s x := by
  have h : p.val.root ∈ p.passed x :=
    mem_filter.mpr ⟨mem_univ _,by rw [p.property.1];exact p.time_pos _⟩
  exact Nat.add_pos_left (card_pos.mpr ⟨_,h⟩) _

theorem credit_tip (s : Finset (Fin n)) (i : Fin n) :
    p.credit s (p.tip i) = n + (p.rank s i - 1) := by
  have he : p.passed (p.tip i) = univ :=
    filter_eq_self.mpr fun j _ => (p.val.born j).isLt
  rw [credit,he,card_univ,Fintype.card_fin]
  rfl

theorem rank_time (s : Finset (Fin n)) (h : p.net.IsTreeVertex x) :
    p.rank s (p.line x) < (p.passed x).card := by
  have hb := (p.tree_iff x).mp h
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · have hh : p.earlier i (p.line x) := (mem_filter.mp hi).2
    unfold earlier at hh
    omega
  intro he
  have hh : p.earlier (p.line x) (p.line x) :=
    (mem_filter.mp (he (show p.line x ∈ p.passed x from
      mem_filter.mpr ⟨mem_univ _,hb⟩))).2
  simp [earlier] at hh

theorem passed_lt (a : p.link x y) (h : p.tick x < p.tick y) :
    (p.passed x).card < (p.passed y).card := by
  have hex : ∃ j, (p.val.born j).val = p.tick x := by
    rcases x.property with he|⟨j,_,hj⟩|⟨_,he⟩
    · exact ((p.has_child a).ne he).elim
    · exact ⟨_,hj⟩
    exact ⟨_,he⟩
  obtain ⟨j,hj⟩ := hex
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 h⟩,?_⟩
  intro he
  have hm : j ∈ p.passed y := mem_filter.mpr ⟨mem_univ _,hj ▸ h⟩
  exact hj.not_lt (mem_filter.mp (he hm)).2

end Plan

end NetworkNodalBoundsChallenge
