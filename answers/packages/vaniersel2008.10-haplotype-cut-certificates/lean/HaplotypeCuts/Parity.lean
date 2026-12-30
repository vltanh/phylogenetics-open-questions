module

public import HaplotypeCuts.ParityDefs
public import HaplotypeCuts.Strip

@[expose] public section

namespace HaplotypeCuts

open Finset

variable {J : Type*} {S : Finset (Genotype J)} {g f : Genotype J}
  {u v : Haplotype J} {P : Finset (Haplotype J)} {i j k : J} {r s a b : Bool}

theorem bool_pair : ∀ x y : Bool, x ≠ y → x = !y := by decide

theorem fixed_inj : Function.Injective fixed := by
  intro x y
  cases x <;> cases y <;> decide

theorem other_fixed (x : Fin 3) (a : Bool) (h : x ≠ fixed a) (h' : x ≠ 2) :
    x = fixed (!a) := by
  cases a <;> simp [fixed] at * <;> omega

theorem phase_bit :
    ∀ a b x y x' y' : Bool, x ≠ x' → y ≠ y' → (x = a → y ≠ b) → (x' = a → y' ≠ b) →
      (x != y) = (a == b) := by decide

theorem forced_fixed (hP : Covers S P) (miss : ∀ w ∈ P, w i = a → w j ≠ b)
    (hg : g ∈ S) (hi : g i = fixed a) : g j = fixed (!b) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hP g hg
  have xy := fixed_iff.mp hi
  exact fixed_iff.mpr ⟨bool_pair _ _ (miss x hx xy.1), bool_pair _ _ (miss y hy xy.2)⟩

theorem pair_allowed (hP : Covers S P) (perf : Perfect P) (hu : u ∈ P) (hv : v ∈ P)
    (res : blend u v = g) (hi : g i = 2) (hj : g j = 2) :
    Allowed S i j (u i != u j) ∧ ∀ x ∈ P, ∀ y ∈ P, x i ≠ y i → x j ≠ y j →
      (x i != x j) = (u i != u j) := by
  obtain ⟨a, b, h⟩ := perf i j
  have p := phase_bit a b _ _ _ _ ((blend_two_iff ..).mp (res ▸ hi))
    ((blend_two_iff ..).mp (res ▸ hj)) (h u hu) (h v hv)
  rw [p]
  refine ⟨⟨a, b, rfl, ?_⟩, fun x hx y hy hxi hxj =>
    phase_bit a b _ _ _ _ hxi hxj (h x hx) (h y hy)⟩
  intro f hf
  exact ⟨forced_fixed hP h hf, forced_fixed hP (fun w hw hwb hwa => h w hw hwa hwb) hf⟩

/-- `lem:phase` A perfect family satisfies the missing-pair and triangle tests. -/
theorem true_phase_passes (hP : Covers S P) (perf : Perfect P) (hu : u ∈ P) (hv : v ∈ P)
    (res : blend u v = g) (hi : g i = 2) (hj : g j = 2) :
    Passes S i j (u i != u j) := by
  obtain ⟨allow, all⟩ := pair_allowed hP perf hu hv res hi hj
  refine ⟨allow, ?_⟩
  intro f hf fi fj k fk
  obtain ⟨x, hx, y, hy, res'⟩ := hP f hf
  refine ⟨_, _, (pair_allowed hP perf hx hy res' fi fk).1,
    (pair_allowed hP perf hx hy res' fj fk).1, ?_⟩
  rw [← all x hx y hy ((blend_two_iff ..).mp (res' ▸ fi)) ((blend_two_iff ..).mp (res' ▸ fj))]
  exact (show ∀ l m n : Bool, ((l != n) != (m != n)) = (l != m) by decide) _ _ _

theorem varying_mask (red : Reduced S) (hg : g ∈ S) (hj : g j = 2)
    (p : ∀ h ∈ S, (h i = fixed a → h j = fixed (!b)) ∧ (h j = fixed b → h i = fixed (!a)))
    (q : ∀ h ∈ S, (h i = fixed (!a) → h j = fixed (!b)) ∧ (h j = fixed b → h i = fixed (! !a))) :
    ∃ h ∈ S, h ≠ g ∧ h i = 2 ∧ h j = 2 := by
  by_contra hn
  refine red g j (!b) ⟨hg, hj, ?_⟩
  intro h hh hne
  by_cases ha : h i = fixed a
  · exact (p h hh).1 ha
  by_cases hi : h i = 2
  · refine other_fixed _ b (fun e => fixed_ne_two _ (((p h hh).2 e).symm.trans hi)) ?_
    exact fun e => hn ⟨h, hh, hne, hi, e⟩
  exact (q h hh).1 (other_fixed _ a ha hi)

theorem mutable_partner (red : Reduced S) (hg : g ∈ S) (hi : g i = 2) (hj : g j = 2)
    (p : Allowed S i j r) (q : Allowed S i j s) (ne : r ≠ s) :
    ∃ h ∈ S, h ≠ g ∧ h i = 2 ∧ h j = 2 := by
  obtain ⟨a, b, rfl, p⟩ := p
  obtain ⟨c, e, rfl, q⟩ := q
  have mask : ∀ x y z w : Bool, (x == y) ≠ (z == w) →
      (z = !x ∧ w = y) ∨ (z = x ∧ w = !y) := by decide
  rcases mask a b c e ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact varying_mask red hg hj p q
  obtain ⟨h, hh, hn, hj', hi'⟩ := varying_mask (i := j) (a := b) (b := c)
    red hg hi (fun x hx => (p x hx).symm) (fun x hx => (q x hx).symm)
  exact ⟨h, hh, hn, hi', hj'⟩

theorem sparse_partner (sp : Sparse S 2) (hg : g ∈ S) (hf : f ∈ S) (hfg : f ≠ g)
    (gi : g i = 2) (fi : f i = 2) (red : Reduced S) (gk : g k = 2) (fk : f k ≠ 2)
    (p : Allowed S i k r) (q : Allowed S i k s) : r = s := by
  classical
  by_contra hn
  obtain ⟨h, hh, hne, hi, hk⟩ := mutable_partner red hg gi gk p q hn
  have neq : h ≠ f := fun e => fk (e ▸ hk)
  have sub : ({h, f, g} : Finset _) ⊆ S.filter fun u => u i = 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hh, hf, hg, hi, fi, gi]
  have bad := (card_le_card sub).trans (sp i)
  simp [card_insert_of_notMem, neq, hne, hfg] at bad

theorem fixed_common (hP : Covers S P) (perf : Perfect P)
    (hg : g ∈ S) (hf : f ∈ S) (gi : g i = 2) (fi : f i = 2)
    (gk : g k ≠ 2) (fk : f k ≠ 2) : g k = f k := by
  obtain ⟨a, b, h⟩ := perf k i
  have gp : g k ≠ fixed a := fun e => fixed_ne_two _ ((forced_fixed hP h hg e).symm.trans gi)
  have fp : f k ≠ fixed a := fun e => fixed_ne_two _ ((forced_fixed hP h hf e).symm.trans fi)
  exact (other_fixed _ a gp gk).trans (other_fixed _ a fp fk).symm

theorem triangle_forces (sp : Sparse S 2) (red : Reduced S) (hg : g ∈ S)
    (hf : f ∈ S) (hfg : f ≠ g) (gi : g i = 2) (gj : g j = 2)
    (fi : f i = 2) (fj : f j = 2) (gk : g k = 2) (fk : f k ≠ 2)
    (p : Passes S i j r) (q : Passes S i j s) : r = s := by
  obtain ⟨a, b, h, h', rfl⟩ := p.2 g hg gi gj k gk
  obtain ⟨x, y, l, l', rfl⟩ := q.2 g hg gi gj k gk
  rw [sparse_partner sp hg hf hfg gi fi red gk fk h l,
    sparse_partner sp hg hf hfg gj fj red gk fk h' l']

/-- `lem:phase` At most one disagreement bit passes on a feasible reduced input. -/
theorem unique_phase (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2) (red : Reduced S)
    (hg : g ∈ S) (gi : g i = 2) (gj : g j = 2)
    (p : Passes S i j r) (q : Passes S i j s) : r = s := by
  by_contra ne
  obtain ⟨f, hf, hfg, fi, fj⟩ := mutable_partner red hg gi gj p.1 q.1 ne
  apply hfg
  funext k
  by_cases gk : g k = 2
  · by_cases fk : f k = 2
    · exact fk.trans gk.symm
    exact (ne (triangle_forces sp red hg hf hfg gi gj fi fj gk fk p q)).elim
  by_cases fk : f k = 2
  · exact (ne (triangle_forces sp red hf hg hfg.symm fi fj gi gj fk gk p q)).elim
  exact fixed_common hP perf hf hg fi gi fk gk

theorem mate_unique (res : blend u v = g) : otherHaplotype g u = v := by
  subst g
  funext j
  cases hu : u j <;> cases hv : v j <;> simp [blend, otherHaplotype, hu, hv]

variable [Fintype J] [LinearOrder J]

theorem reference_eq (S : Finset (Genotype J)) (g : Genotype J) :
    reference S g = phasePattern S g := by
  funext i
  simp [reference, phasePair, bitsAt]

theorem support_eq (S : Finset (Genotype J)) :
    support S = S.image (reference S) ∪ S.image (fun g => otherHaplotype g (reference S g)) := by
  simp only [support, image_image]
  rfl

theorem reference_resolves (S : Finset (Genotype J)) (g : Genotype J) :
    blend (reference S g) (otherHaplotype g (reference S g)) = g := by
  funext j
  by_cases h : g j = 2
  · rw [h, blend_two_iff]
    simp [otherHaplotype, h]
  have h' : g j = 0 ∨ g j = 1 := by omega
  rcases h' with h' | h' <;> simp [blend, otherHaplotype, reference_eq, phasePattern, h']

theorem oriented_reference (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2)
    (red : Reduced S) (hg : g ∈ S) (hu : u ∈ P) (hv : v ∈ P) (res : blend u v = g)
    (orient : ∀ h : (Finset.univ.filter fun j => g j = 2).Nonempty,
      u ((Finset.univ.filter fun j => g j = 2).min' h) = false) :
    reference S g = u := by
  rw [reference_eq]
  funext j
  by_cases hj : g j = 2
  · let T := Finset.univ.filter fun j => g j = 2
    have ht : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    let i := T.min' ht
    have hi : g i = 2 := (mem_filter.mp (T.min'_mem ht)).2
    have p := true_phase_passes hP perf hu hv res hi hj
    have ho : u i = false := orient ht
    rw [ho] at p
    have p' : Passes S i j (u j) := by simpa using p
    change (if g j = 2 then if h : T.Nonempty then decide (Passes S (T.min' h) j true)
      else false else decide (g j = 1)) = u j
    rw [ite_eq_left hj, dite_eq_left ht]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun q => unique_phase hP perf sp red hg hi hj p' q, fun h => h ▸ p'⟩
  have he : g j = fixed (u j) := by
    rw [← res, fixed_iff]
    exact ⟨rfl, (not_not.mp fun h => hj (res ▸ (blend_two_iff _ _ j).mpr h)).symm⟩
  simp only [phasePattern, ite_eq_right hj, he]
  cases u j <;> decide

/-- `thm:forced` Every perfect resolution uses the canonical unordered pair. -/
theorem forced_pair (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2)
    (red : Reduced S) (hg : g ∈ S) (hu : u ∈ P) (hv : v ∈ P) (res : blend u v = g) :
    (reference S g = u ∧ otherHaplotype g (reference S g) = v) ∨
    (reference S g = v ∧ otherHaplotype g (reference S g) = u) := by
  let T := Finset.univ.filter fun j => g j = 2
  by_cases orient : ∀ ht : T.Nonempty, u (T.min' ht) = false
  · have he := oriented_reference hP perf sp red hg hu hv res orient
    exact Or.inl ⟨he, by rw [he]; exact mate_unique res⟩
  have opp : ∀ ht : T.Nonempty, v (T.min' ht) = false := by
    intro ht
    have hi : g (T.min' ht) = 2 := (mem_filter.mp (T.min'_mem ht)).2
    have hn := (blend_two_iff u v (T.min' ht)).mp (res ▸ hi)
    have ht' : u (T.min' ht) ≠ false := fun e => orient (fun _ => e)
    exact (show ∀ a b : Bool, a ≠ b → a ≠ false → b = false by decide) _ _ hn ht'
  have res' := (blend_symm v u).trans res
  have he := oriented_reference hP perf sp red hg hv hu res' opp
  exact Or.inr ⟨he, by rw [he]; exact mate_unique res'⟩

/-- `thm:forced` Every perfect resolution contains the canonical support. -/
theorem support_subset (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2)
    (red : Reduced S) : support S ⊆ P := by
  rw [support_eq]
  intro x hx
  have mem (f : Genotype J) (hf : f ∈ S) :
      reference S f ∈ P ∧ otherHaplotype f (reference S f) ∈ P := by
    obtain ⟨u, hu, v, hv, res⟩ := hP f hf
    rcases forced_pair hP perf sp red hf hu hv res with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e', e] <;> simp [hu, hv]
  rcases mem_union.mp hx with h | h
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    exact (mem f hf).1
  obtain ⟨f, hf, rfl⟩ := mem_image.mp h
  exact (mem f hf).2

/-- `thm:forced` Canonical pairs always resolve the matrix. -/
theorem support_covers (S : Finset (Genotype J)) : Covers S (support S) := by
  rw [support_eq]
  intro g hg
  exact ⟨_, mem_union_left _ (mem_image_of_mem _ hg), _,
    mem_union_right _ (mem_image_of_mem (fun f => otherHaplotype f (reference S f)) hg),
    reference_resolves S g⟩

end HaplotypeCuts
