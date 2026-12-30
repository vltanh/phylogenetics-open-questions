module

public import MdcKernel.Bellman

@[expose] public section

namespace MdcKernel

variable {α : Type*} [DecidableEq α]

/-- Cost on the terminal edges of the observed species tree. -/
def terminalCost (g : Tree α) : ℕ :=
  ∑ x ∈ leaves g, extra g {x}

theorem singleton_clade (s : Tree α) (x : α) (hx : x ∈ leaves s) :
    {x} ∈ clades s := by
  induction s with
  | leaf y =>
    have e : x = y := by simpa [leaves] using hx
    simp [clades, e]
  | node l r il ir =>
    rw [leaves] at hx
    rw [clades]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp il ir)

theorem representative_exists (g : Tree α) (u : Finset α) (hu : u.Nonempty)
    (sub : u ⊆ leaves g) :
    ∃ t : Tree α, Valid t ∧ leaves t = u ∧ ∀ a, lineages t a ≤ lineages g a := by
  induction g generalizing u with
  | leaf x =>
    have e : u = {x} := by
      obtain ⟨y, hy⟩ := hu
      have h : y = x := Finset.mem_singleton.mp (sub hy)
      exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (h ▸ hy))
    exact ⟨.leaf x, trivial, e.symm, fun _ => le_rfl⟩
  | node l r il ir =>
    rw [leaves] at sub
    by_cases hl : u ⊆ leaves l
    · obtain ⟨t, vt, et, ht⟩ := il u hu hl
      refine ⟨t, vt, et, fun a => ?_⟩
      rw [lineages]
      split
      next ha => exact le_of_eq (lineages_of_subset t a (et ▸ sub.trans ha))
      next => exact (ht a).trans (Nat.le_add_right _ _)
    by_cases hr : Disjoint u (leaves l)
    · have hs : u ⊆ leaves r := by
        intro x hx
        exact (Finset.mem_union.mp (sub hx)).resolve_left (Finset.disjoint_left.mp hr hx)
      obtain ⟨t, vt, et, ht⟩ := ir u hu hs
      refine ⟨t, vt, et, fun a => ?_⟩
      rw [lineages]
      split
      next ha => exact le_of_eq (lineages_of_subset t a (et ▸ sub.trans ha))
      next => exact (ht a).trans (Nat.le_add_left _ _)
    have left : (u ∩ leaves l).Nonempty := by
      obtain ⟨x, h, h'⟩ := Finset.not_disjoint_iff.mp hr
      exact ⟨x, Finset.mem_inter.mpr ⟨h, h'⟩⟩
    have right : (u \ leaves l).Nonempty := Finset.sdiff_nonempty.mpr hl
    have rs : u \ leaves l ⊆ leaves r := by
      intro x hx
      obtain ⟨h, nh⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (sub h)).resolve_left nh
    obtain ⟨a, va, ea, ha⟩ := il _ left Finset.inter_subset_right
    obtain ⟨b, vb, eb, hb⟩ := ir _ right rs
    have d : Disjoint (leaves a) (leaves b) := by
      rw [ea, eb]
      exact Finset.disjoint_left.mpr fun _ x y =>
        (Finset.mem_sdiff.mp y).2 (Finset.mem_inter.mp x).2
    have e : leaves a ∪ leaves b = u := by
      rw [ea, eb]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    refine ⟨.node a b, ⟨va, vb, d⟩, e, fun q => ?_⟩
    rw [lineages, lineages, e]
    by_cases h : leaves l ∪ leaves r ⊆ q
    · rw [ite_eq_left h, ite_eq_left (sub.trans h)]
    rw [ite_eq_right h]
    split
    next hq =>
      have hq' : (q ∩ leaves (.node l r)).Nonempty := by
        obtain ⟨x, hx⟩ := hu
        exact ⟨x, Finset.mem_inter.mpr ⟨hq hx, sub hx⟩⟩
      have hz : lineages (.node l r) q ≠ 0 := by
        intro hz
        obtain ⟨x, hx⟩ := hq'
        exact Finset.disjoint_left.mp ((lineages_zero_iff _ _).mp hz)
          (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      rw [lineages, ite_eq_right h] at hz
      omega
    next => exact Nat.add_le_add (ha q) (hb q)

theorem representative_cost (g t s : Tree α) (ht : Valid t)
    (he : leaves t = leaves g) (hd : ∀ a, lineages t a ≤ lineages g a)
    (hs : leaves s = leaves g) :
    dc t s + terminalCost g ≤ dc g s := by
  let d := fun a => extra g a - extra t a
  have cover : (leaves g).image (fun x => ({x} : Finset α)) ⊆ clades s := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact singleton_clade s x (hs.symm ▸ hx)
  have bound : terminalCost g ≤ ∑ a ∈ clades s, d a := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset cover)
    rw [Finset.sum_image]
    · apply le_of_eq
      unfold terminalCost
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hl := lineages_clade t ht (singleton_clade t x (he.symm ▸ hx))
      simp [d, extra, hl]
    · intro x _ y _ heq
      simpa using heq
  refine le_trans (Nat.add_le_add_left bound _) ?_
  unfold dc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have h : extra t a ≤ extra g a := Nat.sub_le_sub_right (hd a) 1
  exact le_of_eq (Nat.add_sub_of_le h)

theorem multicopy_frontier (g : Tree α) :
    ∃ t : Tree α, Valid t ∧ leaves t = leaves g ∧
      ∀ s, Valid s → leaves g ⊆ leaves s →
        ∀ a ∈ clades s, a ∩ leaves g ≠ ∅ →
        ∃ v ∈ clades t, a ∩ leaves g ⊆ v ∧
          (mixedBelow t (a ∩ leaves g) v).card + terminalCost g ≤ inducedCost g s := by
  obtain ⟨t, vt, et, ht⟩ := representative_exists g _ (leaves_nonempty g) (Finset.Subset.refl _)
  refine ⟨t, vt, et, fun s vs hc a ha hn => ?_⟩
  have eq : leaves s ∩ leaves g = leaves g := Finset.inter_eq_right.mpr hc
  have hne := Finset.ne_empty_iff_nonempty.mpr (leaves_nonempty g)
  have ne : leaves s ∩ leaves g ≠ ∅ := by rw [eq]; exact hne
  have er := (restriction_spec _ s vs ne).2.1.trans eq
  have hh := anchor_frontier t s vt vs (et.symm ▸ hc) a ha (et.symm ▸ hn)
  rw [et] at hh
  obtain ⟨v, hv, h, b⟩ := hh
  rw [inducedCost, ite_eq_right ne]
  exact ⟨v, hv, h, (Nat.add_le_add_right b _).trans (representative_cost g t _ vt et ht er)⟩

theorem induced_leaf (g : Tree α) (x : α) :
    inducedCost g (.leaf x) = if x ∈ leaves g then extra g {x} else 0 := by
  by_cases hx : x ∈ leaves g
  · simp [inducedCost, leaves, hx, restrictTo, dc, clades]
  · simp [inducedCost, leaves, hx]

/-- The representatives are fixed before the candidate species tree is chosen.
The same low-cost anchor witnesses every projected clade of that candidate. -/
theorem profile_frontiers {ι : Type*} [Fintype ι] (g : ι → Tree α)
    (w : Finset ι) (hw : w.Nonempty) :
    ∃ t : ι → Tree α, (∀ i, Valid (t i) ∧ leaves (t i) = leaves (g i)) ∧
      ∀ (s : Tree α), Valid s → (∀ i, leaves (g i) ⊆ leaves s) →
      ∀ k : ℕ, ∑ i, inducedCost (g i) s ≤ k →
      (∑ i, terminalCost (g i)) ≤ k ∧
      ∃ i ∈ w, ∀ a ∈ clades s, a ∩ leaves (g i) ≠ ∅ →
        ∃ v ∈ clades (t i), a ∩ leaves (g i) ⊆ v ∧
          (mixedBelow (t i) (a ∩ leaves (g i)) v).card ≤
            (k - ∑ j, terminalCost (g j)) / w.card := by
  choose t ht using fun i => multicopy_frontier (g i)
  refine ⟨t, fun i => ⟨(ht i).1, (ht i).2.1⟩, fun s vs hc k hk => ?_⟩
  have each (i : ι) : terminalCost (g i) ≤ inducedCost (g i) s := by
    have ne : leaves s ∩ leaves (g i) ≠ ∅ := by
      rw [Finset.inter_eq_right.mpr (hc i)]
      exact Finset.ne_empty_iff_nonempty.mpr (leaves_nonempty _)
    obtain ⟨_, _, _, h⟩ := (ht i).2.2 s vs (hc i) _ (root_mem_clades _) ne
    exact (Nat.le_add_left _ _).trans h
  let r := fun i => inducedCost (g i) s - terminalCost (g i)
  have eq : (∑ i, r i) + (∑ i, terminalCost (g i)) = ∑ i, inducedCost (g i) s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (each i)
  have sub : ∑ i ∈ w, r i ≤ ∑ i, r i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨i, hi, hr⟩ := anchor_average r w hw
    (k - ∑ j, terminalCost (g j)) (by omega)
  refine ⟨by omega, i, hi, fun a ha hn => ?_⟩
  obtain ⟨v, hv, hav, h⟩ := (ht i).2.2 s vs (hc i) a ha hn
  exact ⟨v, hv, hav, le_trans (Nat.le_sub_of_add_le h) hr⟩

theorem factor_power_sum {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ s, 1 ≤ q i) (b : ℕ) (hb : 2 ≤ b) :
    ∑ i ∈ s, b ^ q i ≤ b ^ ∑ i ∈ s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, pow_add]
    have h : ∀ i ∈ s, 1 ≤ q i := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    have pos : 1 ≤ ∑ i ∈ s, q i :=
      (h y hy).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
    have lower (n : ℕ) (hn : 1 ≤ n) : 2 ≤ b ^ n := by
      calc
        2 ≤ b ^ 1 := by simpa using hb
        _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn
    have hl := lower _ (hq x (Finset.mem_insert_self _ _))
    have hr := lower _ pos
    refine le_trans (Nat.add_le_add_left (ih h) _) ?_
    have hl' : 1 ≤ b ^ q x - 1 := by omega
    have hr' : 1 ≤ b ^ ∑ i ∈ s, q i - 1 := by omega
    have p := Nat.mul_le_mul hl' hr'
    rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one] at p
    omega

end MdcKernel
