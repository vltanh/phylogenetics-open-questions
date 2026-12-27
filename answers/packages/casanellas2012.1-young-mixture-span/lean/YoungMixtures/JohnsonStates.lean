import YoungMixtures.Affine
import YoungMixtures.JohnsonDefs

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

section States
variable {α : Type} [Fintype α]

theorem statePerm_mem (g : Equiv.Perm α) : statePerm g ∈ group := ⟨g,rfl⟩

@[simp] theorem mem_statePerm (g : Equiv.Perm α) (s : State α) (a : α) :
    g a ∈ (statePerm g s).val ↔ a ∈ s.val := by simp [statePerm]

@[simp] theorem overlap_statePerm (g : Equiv.Perm α) (a b : State α) :
    overlap (statePerm g a) (statePerm g b) = overlap a b := by
  apply Fin.ext
  simp [overlap,statePerm,← Finset.map_inter]

theorem transitive (a b : State α) : ∃ g ∈ group, g a = b := by
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_map_finset_eq a.val b.val (a.property.trans b.property.symm)
  exact ⟨statePerm g,statePerm_mem g,Subtype.ext hg⟩

theorem invariant_root_constant {K : Type} (π : State α → K)
    (hπ : VectorInvariant group π) (a : State α) : ∀ b, π b = π a := by
  intro b
  obtain ⟨g,hg,hab⟩ := transitive a b
  simpa only [hab] using hπ g hg a

end States

section Fibers
variable {α : Type} [Fintype α]

def bit (s : Fin 8) (i : Fin 3) : Bool := s.val.testBit i.val

def mask (x : Fin 3 → State α) (a : α) : Fin 8 :=
  ⟨(if a ∈ (x 0).val then 1 else 0) +
    (if a ∈ (x 1).val then 2 else 0) +
    (if a ∈ (x 2).val then 4 else 0),by split_ifs <;> omega⟩

theorem bit_mask (x : Fin 3 → State α) (a : α) (i : Fin 3) :
    bit (mask x a) i = true ↔ a ∈ (x i).val := by
  fin_cases i <;>
    by_cases h₀ : a ∈ (x 0).val <;>
    by_cases h₁ : a ∈ (x 1).val <;>
    by_cases h₂ : a ∈ (x 2).val <;>
    norm_num [bit, mask, Nat.testBit_eq_decide_div_mod_eq, h₀, h₁, h₂]

def count (x : Fin 3 → State α) (s : Fin 8) : ℕ :=
  Fintype.card {a : α // mask x a = s}

theorem sum_by_mask {K : Type} [Semiring K] (x : Fin 3 → State α) (f : Fin 8 → K) :
    ∑ a, f (mask x a) = ∑ s, (count x s : K) * f s := by
  simpa [count,Finset.sum_const,nsmul_eq_mul] using
    (Fintype.sum_fiberwise' (mask x) f).symm

theorem count_total (x : Fin 3 → State α) : ∑ s, count x s = Fintype.card α := by
  simpa using (sum_by_mask (K := ℕ) x (fun _ => 1)).symm

theorem count_single (x : Fin 3 → State α) (i : Fin 3) :
    (∑ s, if bit s i then count x s else 0) = 2 := by
  have h := sum_by_mask (K := ℕ) x (fun s => if bit s i then 1 else 0)
  have hs : (∑ a : α, if bit (mask x a) i then (1 : ℕ) else 0) = (x i).val.card := by
    simp only [bit_mask]
    simp
  simpa only [Nat.cast_id, mul_ite,mul_one,mul_zero,hs,(x i).property] using h.symm

theorem count_pair (x : Fin 3 → State α) (i j : Fin 3) :
    (∑ s, if bit s i && bit s j then count x s else 0) =
      ((x i).val ∩ (x j).val).card := by
  have h := sum_by_mask (K := ℕ) x (fun s => if bit s i && bit s j then 1 else 0)
  have hs : (∑ a : α, if bit (mask x a) i && bit (mask x a) j then (1 : ℕ) else 0) =
      ((x i).val ∩ (x j).val).card := by
    simp only [Bool.and_eq_true, bit_mask]
    simp
    congr 1
    ext a
    simp
  simpa only [Nat.cast_id, mul_ite,mul_one,mul_zero,hs] using h.symm

/-- Equal Venn-cell cardinalities literally give a permutation of the ground set. -/
theorem orbit_of_counts (x y : Fin 3 → State α) (h : ∀ s, count x s = count y s) :
    ∃ g : Equiv.Perm α, ∀ i, statePerm g (x i) = y i := by
  let e : ∀ s, {a : α // mask x a = s} ≃ {a : α // mask y a = s} :=
    fun s => Fintype.equivOfCardEq (h s)
  let g : Equiv.Perm α := Equiv.ofFiberEquiv e
  have hg (a : α) : mask y (g a) = mask x a := Equiv.ofFiberEquiv_map e a
  refine ⟨g,?_⟩
  intro i
  apply Subtype.ext
  apply Finset.ext
  intro a
  obtain ⟨b,rfl⟩ := g.surjective a
  rw [mem_statePerm,← bit_mask x b i,← bit_mask y (g b) i,hg]

theorem counts_statePerm (g : Equiv.Perm α) (x : Fin 3 → State α) (s : Fin 8) :
    count (fun i => statePerm g (x i)) s = count x s := by
  have hm (a : α) : mask (fun i => statePerm g (x i)) (g a) = mask x a := by
    apply Fin.ext
    simp [mask]
  apply Fintype.card_congr
  exact {
    toFun := fun a => ⟨g.symm a.val,by
      have h := hm (g.symm a.val)
      rw [g.apply_symm_apply] at h
      exact h.symm.trans a.property⟩
    invFun := fun a => ⟨g a.val,(hm a.val).trans a.property⟩
    left_inv := by intro a; apply Subtype.ext; exact g.apply_symm_apply _
    right_inv := by intro a; apply Subtype.ext; exact g.symm_apply_apply _ }

/-- Pair orbits are determined by intersection size, proved through their four Venn cells. -/
theorem pair_orbit (a b a' b' : State α) (h : overlap a b = overlap a' b') :
    ∃ g : Equiv.Perm α, statePerm g a = a' ∧ statePerm g b = b' := by
  let x : Fin 3 → State α := ![a,b,b]
  let y : Fin 3 → State α := ![a',b',b']
  have hzero (z : Fin 3 → State α) (hz : z 1 = z 2) (s : Fin 8)
      (hs : bit s 1 ≠ bit s 2) : count z s = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨u,hu⟩
    apply hs
    have h₁ := bit_mask z u 1
    have h₂ := bit_mask z u 2
    rw [hu,hz] at h₁
    rw [hu] at h₂
    have hi := h₁.trans h₂.symm
    cases hb₁ : bit s 1 <;> cases hb₂ : bit s 2 <;> simp_all
  have hx0 := count_single x 0
  have hx1 := count_single x 1
  have hy0 := count_single y 0
  have hy1 := count_single y 1
  have hx01 := count_pair x 0 1
  have hy01 := count_pair y 0 1
  have hxt := count_total x
  have hyt := count_total y
  have hov : (a.val ∩ b.val).card = (a'.val ∩ b'.val).card := congrArg Fin.val h
  have hx2 := hzero x rfl 2 (by decide)
  have hx3 := hzero x rfl 3 (by decide)
  have hx4 := hzero x rfl 4 (by decide)
  have hx5 := hzero x rfl 5 (by decide)
  have hy2 := hzero y rfl 2 (by decide)
  have hy3 := hzero y rfl 3 (by decide)
  have hy4 := hzero y rfl 4 (by decide)
  have hy5 := hzero y rfl 5 (by decide)
  change (∑ s, if bit s 0 && bit s 1 then count x s else 0) =
    (a.val ∩ b.val).card at hx01
  change (∑ s, if bit s 0 && bit s 1 then count y s else 0) =
    (a'.val ∩ b'.val).card at hy01
  norm_num [Fin.sum_univ_succ, bit, Nat.testBit_eq_decide_div_mod_eq] at hx0 hx1 hy0 hy1 hx01 hy01 hxt hyt
  have hc : ∀ s, count x s = count y s := by
    intro s
    fin_cases s
    · change count x 0 = count y 0; omega
    · change count x 1 = count y 1; omega
    · change count x 2 = count y 2; omega
    · change count x 3 = count y 3; omega
    · change count x 4 = count y 4; omega
    · change count x 5 = count y 5; omega
    · change count x 6 = count y 6; omega
    · change count x 7 = count y 7; omega
  obtain ⟨g,hg⟩ := orbit_of_counts x y hc
  exact ⟨g,hg 0,hg 1⟩

end Fibers

def referencePair (q : ℕ) (r : Fin 3) : JState q × JState q :=
  if r = 0 then (edge q 0 1 (by decide),edge q 2 3 (by decide))
  else if r = 1 then (edge q 0 1 (by decide),edge q 0 2 (by decide))
  else (edge q 0 1 (by decide),edge q 0 1 (by decide))

@[simp] theorem overlap_referencePair (q : ℕ) (r : Fin 3) :
    overlap (referencePair q r).1 (referencePair q r).2 = r := by
  fin_cases r <;> apply Fin.ext <;> norm_num [referencePair, overlap, edge, Finset.card_pair,
    Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]
  · ext a
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with hh | hh <;>
      exact absurd (Sum.inl.inj hh) (by decide)
  · apply Finset.card_eq_one.mpr
    refine ⟨Sum.inl 0, ?_⟩
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₁ with rfl | rfl
      · rfl
      · rcases h₂ with h₂ | h₂
        · exact h₂
        · exact False.elim (absurd (Sum.inl.inj h₂) (by decide))
    · intro h
      exact ⟨Or.inl h, Or.inl h⟩
  · apply Finset.card_eq_two.mpr
    refine ⟨Sum.inl 0, Sum.inl 1, (fun h => absurd (Sum.inl.inj h) (by decide)), ?_⟩
    ext a
    simp

theorem matrix_as_overlap {K : Type} (q : ℕ) (M : Matrix (JState q) (JState q) K)
    (hM : MatrixInvariant group M) :
    ∃ v : Fin 3 → K, ∀ a b, M a b = v (overlap a b) := by
  refine ⟨fun r => M (referencePair q r).1 (referencePair q r).2,?_⟩
  intro a b
  obtain ⟨g,hga,hgb⟩ := pair_orbit (referencePair q (overlap a b)).1
    (referencePair q (overlap a b)).2 a b (overlap_referencePair _ _)
  simpa only [hga,hgb] using hM (statePerm g) (statePerm_mem g)
    (referencePair q (overlap a b)).1 (referencePair q (overlap a b)).2

end YoungMixtures.Johnson
