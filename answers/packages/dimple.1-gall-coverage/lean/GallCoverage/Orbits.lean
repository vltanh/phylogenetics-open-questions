module

public import GallCoverage.OrbitDefs
public import GallCoverage.Bits

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma split_charge (l : List Fan) :
    load (l.flatMap Fan.output) + mass l Fan.sources =
      load (l.map Fan.size) + mass l Fan.bits + mass l Fan.spare := by
  induction l with
  | nil => simp [mass,load]
  | cons f l ih =>
    have a := f.pos
    have localBound :
        load f.output + f.sources = (f.size-2) + f.bits + f.spare := by
      cases e : f.paired <;>
        simp [load,Fan.output,Fan.sources,Fan.units,Fan.bits,Fan.spare,e]
      split_ifs <;> omega
    simp only [load,mass,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons] at ih localBound ⊢
    omega

lemma join_charge (l : List Fan) :
    load (l.flatMap Fan.output) + mass l Fan.units + 2*mass l Fan.links =
      load (l.map Fan.size) + mass l Fan.size := by
  induction l with
  | nil => simp [mass,load]
  | cons f l ih =>
    have a := f.pos
    have localBound :
        load f.output + f.units + 2*f.links = (f.size-2) + f.size := by
      cases e : f.paired <;>
        simp [load,Fan.output,Fan.units,Fan.links,e] <;>
        split_ifs <;> omega
    simp only [load,mass,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons] at ih localBound ⊢
    omega

/-- `lem:orbit` -/
theorem orbit_balance (splits joins : List Fan) (tips : ℕ)
    (h : balanced splits joins tips) :
    mass splits Fan.bits + mass splits Fan.spare +
      mass joins Fan.units + 2*mass joins Fan.links =
    mass joins Fan.size + mass splits Fan.sources := by
  have s := split_charge splits
  have m := join_charge joins
  have total := (h.map (fun n => n-2)).sum_eq
  have z : (List.replicate tips 0 : List ℕ).sum = 0 := by
    simp [List.sum_replicate]
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,
    List.map_replicate,show (1:ℕ)-2 = 0 by decide,z] at total
  unfold load at s m
  omega

/-- `lem:channels` -/
theorem channel_count (e b r : ℕ) (c : channels e b r) :
    e ≤ r + 2*b ∨ (e = 1 ∧ b = 0 ∧ r = 0) := by
  obtain ⟨reach,alone,closed⟩ := c
  by_cases all : ∀ i, ∃ v, reach i v
  · choose hit h using all
    have le := Fintype.card_le_of_injective hit (fun i j eq =>
      alone i j _ (h i) (eq.symm ▸ h j))
    left
    simpa [Encounter,mul_comm] using le
  · push Not at all
    obtain ⟨i,no⟩ := all
    exact Or.inr (closed i (not_exists.mpr no))

lemma spare_bit (l : List Fan) (h : ∃ f ∈ l, f.paired = false ∧ 2 < f.size) :
    0 < mass l Fan.spare := by
  obtain ⟨f,hf,e,sz⟩ := h
  have p : 0 < Fan.spare f := by simp [Fan.spare,e]; omega
  exact p.trans_le (List.le_sum_of_mem (List.mem_map.mpr ⟨_,hf,rfl⟩))

/-- `thm:group` -/
theorem generator_symmetry {G V : Type*} [Fintype G] (D : BinaryAction G V)
    (k a : ℕ) (o : OrbitData D k a) :
    Fintype.card G ≤ 2^(k-a) ∨
      (a = k ∧ mass o.splits Fan.sources = 1 ∧ Fintype.card G ≤ 2) := by
  have f := o.fixed
  have pay := orbit_balance _ _ _ o.incidence
  rw [o.charge,←o.orientations] at pay
  have bits := orientation_bound D
  rcases channel_count _ _ _ o.paths with channels|⟨one,zero,eq⟩
  · exact Or.inl (bits.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases h : a < k
  · left
    rcases o.predecessor one zero (by omega) h with collision|extra
    · exact (forced_orientation D collision).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have := spare_bit _ extra
      exact bits.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have total : mass o.joins Fan.units ≤ k := by
    refine le_trans ?_ o.charge.le
    generalize o.joins = ls
    induction ls with
    | nil => simp [mass]
    | cons g ls ih =>
      have p := g.pos
      have small : g.units ≤ g.size := by simp only [Fan.units]; split <;> omega
      simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
      omega
  exact Or.inr ⟨by omega,one,bits.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show D.folds.card ≤ 1 by omega)).trans
      (by decide))⟩

end GallCoverageProof
