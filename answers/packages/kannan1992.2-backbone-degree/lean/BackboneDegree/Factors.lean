module
public import BackboneDegree.Assembly
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


abbrev refinements (C : Fin k → Fin n → Fin r) (H : Finset (Finset (Fin n)))
    (s : Finset (Fin n)) := countShapes Fin.val s (refines C H)

abbrev options (C : Fin k → Fin n → Fin r) (D : Finset (Finset (Fin n))) :=
  countShapes LocalKey D (fun a => Allowed C (spread a))

theorem Parts.large (h : Parts D) (hn : 1 < D.card) : 1 < (spread D).card := by
  by_contra! he
  apply Nat.not_le.mpr hn
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨x,hx⟩ := h.ne a ha
  obtain ⟨y,hy⟩ := h.ne b hb
  have eq := card_le_one.mp he _ (in_spread ha hx) _ (in_spread hb hy)
  by_contra ne
  exact disjoint_left.mp (h.separate _ ha _ hb ne) hx (eq.symm ▸ hy)

theorem Parts.lift_half (h : Parts D) (_ha : s ∈ D) {x : Fin n} (hx : x ∈ s)
    (he : E ∈ halves D s) : spread E ∈ halves (spread D) x := by
  obtain ⟨hlt,hs⟩ := half_iff.mp he
  obtain ⟨sub,ne⟩ := Finset.ssubset_iff_subset_ne.mp hlt
  exact half_iff.mpr ⟨Finset.ssubset_iff_subset_ne.mpr
    ⟨spread_sub sub,fun e => ne (h.distinct sub (Subset.refl _) e)⟩,in_spread hs hx⟩

theorem at_port (h : Parts D) (hn : 1 < D.card) (he : D ⊆ H)
    (hs : s ∈ D) {x : Fin n} (hx : x ∈ s)
    (hu : u ∈ halves (spread D) x) (hp : refines C H u)
    (hq : refines C H (spread D \ u)) :
    ∃ E ∈ halves D s, spread E = u := by
  obtain ⟨hu',hxu⟩ := half_iff.mp hu
  obtain ⟨sub,ne⟩ := Finset.ssubset_iff_subset_ne.mp hu'
  obtain ⟨E,hE,h'⟩ := h.respects hn sub (fun _ hv => hp.2 _ (he hv)) (fun _ hv => hq.2 _ (he hv))
  have m := (h.contains hs hx hE).mp (h'.symm ▸ hxu)
  exact ⟨E,half_iff.mpr ⟨Finset.ssubset_iff_subset_ne.mpr
    ⟨hE,fun eq => ne (h'.symm.trans (congrArg spread eq))⟩,m⟩,h'⟩

theorem refine_forks (h : Parts D) (hn : 1 < D.card) (he : D ⊆ H)
    (hs : s ∈ D) (hp : refines C H (spread D)) :
    refinements C H (spread D) = ∑ E ∈ halves D s,
      refinements C H (spread E) * refinements C H (spread (D \ E)) := by
  obtain ⟨x,hx⟩ := h.ne _ hs
  rw [refinements,count_forks _ _ _ x (in_spread hs hx) (h.large hn) (Fin.val_injective.injOn) hp]
  symm
  apply sum_of_injOn spread
  · exact fun _ ha _ hb eq => h.distinct (ssubset_def.mp (half_iff.mp ha).1).1
      (ssubset_def.mp (half_iff.mp hb).1).1 eq
  · exact fun _ ha => h.lift_half hs hx ha
  · intro u hu hne
    by_cases a : refines C H u
    · by_cases b : refines C H (spread D \ u)
      · obtain ⟨E,hm,eq⟩ := at_port h hn he hs hx hu a b
        exact (hne ⟨E,hm,eq⟩).elim
      rw [count_zero _ b,mul_zero]
    rw [count_zero _ a,zero_mul]
  · intro E hm
    rw [h.diff (ssubset_def.mp (half_iff.mp hm).1).1]

theorem distribute (hl : Laminar H) (hs : s ∈ H)
    (ha : ∀ a ∈ H, Allowed C a)
    (hd : Parts D) (he : D ⊆ children H s) (hn : D.Nonempty) :
    refinements C H (spread D) = options C D * ∏ a ∈ D, refinements C H a := by
  induction sz : D.card using Nat.strong_induction_on generalizing D with
  | ind d ih =>
    subst d
    obtain ⟨a,aa⟩ := hn
    by_cases hm : 1 < D.card
    · by_cases hp : Allowed C (spread D)
      · have full : refines C H (spread D) := ⟨hp,fun _ hu => spread_nested hl hs he hu⟩
        rw [refine_forks hd hm (fun _ h => (child_sub (he h)).1) aa full,
          options,count_forks _ _ _ _ aa hm hd.keys hp,sum_mul]
        refine sum_congr rfl fun E hE => ?_
        obtain ⟨lt,mem⟩ := half_iff.mp hE
        have sub := (ssubset_def.mp lt).1
        have lt' := diff_smaller hE
        have hne := sdiff_nonempty.mpr (ssubset_def.mp lt).2
        have sub' := (ssubset_def.mp lt').1
        rw [ih _ (card_lt_card lt) (hd.sub sub) (Subset.trans sub he) ⟨_,mem⟩ rfl,
          ih _ (card_lt_card lt') (hd.sub sub') (Subset.trans sub' he) hne rfl,
          ← prod_sdiff sub]
        unfold options
        ring
      have hn' : ¬refines C H (spread D) := fun g => hp g.1
      rw [refinements,count_zero _ hn',options,count_zero _ (P := fun a => Allowed C (spread a))
        (s := D) hp,zero_mul]
    have h := eq_singleton_iff_unique_mem.mpr
      ⟨aa,fun u hu => card_le_one.mp (Nat.le_of_not_gt hm) _ hu _ aa⟩
    have hpa := ha a (child_sub (he aa)).1
    subst D
    have heq : spread {a} = a := by simp [spread]
    have hpc : Allowed C (spread {a}) := by rw [heq]; exact hpa
    rw [heq,options,one_count _ (P := fun b => Allowed C (spread b)) hpc,
      one_mul,prod_singleton]

end BackboneDegree
