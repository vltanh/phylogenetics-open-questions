module
public import ColorBuild.Defs

@[expose] public section


/-! ## Connectivity and finite palette bounds -/

open Finset
namespace ColorBuild

variable {α β : Type*} [DecidableEq α]

lemma connected_map {R : α → α → α → Prop} {U : Finset α} (f : α → β)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y z → f x = f y)
    {x y : α} (h : Connected R U x y) : f x = f y := by
  induction h with
  | refl _ => rfl
  | edge hx hy hz hR =>
    rcases hR with hR | hR
    · exact hf _ hx _ hy _ hz hR
    · exact (hf _ hy _ hx _ hz hR).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma exists_other {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, i ≠ j := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have := congrArg Fin.val he
    simp only at this
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro he
    exact h (congrArg Fin.val he)

lemma palette_eq {n : ℕ} {U : Finset α} {c : α → ℕ} (rep : Fin n → α)
    (hm : ∀ i, rep i ∈ U) (hi : Function.Injective fun i => c (rep i))
    (hc : (U.image c).card ≤ n) : U.image c = univ.image (fun i => c (rep i)) := by
  have hs : univ.image (fun i => c (rep i)) ⊆ U.image c := by
    intro q hq
    rcases mem_image.mp hq with ⟨i, _, rfl⟩
    exact mem_image.mpr ⟨rep i, hm i, rfl⟩
  have hcard : (univ.image (fun i => c (rep i))).card = n := by
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  exact (eq_of_subset_of_card_le hs (by omega)).symm

lemma palette_card {n : ℕ} {U : Finset α} {c : α → ℕ} (rep : Fin n → α)
    (hm : ∀ i, rep i ∈ U) (hi : Function.Injective fun i => c (rep i))
    (hc : (U.image c).card ≤ n) : (U.image c).card = n := by
  rw [palette_eq rep hm hi hc, card_image_of_injective _ hi, card_univ,
    Fintype.card_fin]

lemma buildCost_empty {R : α → α → α → Prop} {U : Finset α}
    (hcard : 2 ≤ U.card) (hR : ¬HasTriplet R U) {cost : ℕ}
    (h : BuildCost R U cost) : cost = 1 := by
  cases h with
  | leaf _ hs => omega
  | star => rfl
  | branch _ _ _ hh _ _ => exact False.elim (hR hh)

variable {k p : ℕ}

@[simp] lemma mem_ownerSet (i : Fin k) (x : Taxon k p) :
    x ∈ ownerSet i ↔ x.1 = i := by simp [ownerSet]

@[simp] lemma a_ne (i : Fin k) : a (p := p) i false ≠ a i true := by simp [a]
@[simp] lemma d_ne (i : Fin k) (j : Fin p) : d i j false ≠ d i j true := by simp [d]

lemma instance_top_key {x y z : Taxon k p} (h : Instance k p x y z) :
    topKey x = topKey y := by cases h <;> rfl

/-- Every member of the instance is a genuine rooted triplet on three distinct leaves. -/
lemma instance_distinct {x y z : Taxon k p} (hR : Instance k p x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases hR <;> simp_all [a, d]

lemma connected_top_key {U : Finset (Taxon k p)} {x y : Taxon k p}
    (h : Connected (Instance k p) U x y) : topKey x = topKey y :=
  connected_map topKey (fun _ _ _ _ _ _ hR => instance_top_key hR) h

lemma connected_of_top_key (hk : 2 ≤ k) {x y : Taxon k p}
    (hkey : topKey x = topKey y) : Connected (Instance k p) univ x y := by
  rcases x with ⟨i, s, b⟩
  rcases y with ⟨i', t, e⟩
  have hih : i = i' := congrArg Prod.fst hkey
  subst i'
  obtain ⟨j, hij⟩ := exists_other hk i
  cases s with
  | none =>
    cases t with
    | some l => simp [topKey] at hkey
    | none =>
      cases b <;> cases e
      · exact Connected.refl (mem_univ _)
      · exact Connected.edge (mem_univ _) (mem_univ _) (mem_univ _)
          (Or.inl (Instance.anchor i j hij))
      · exact Connected.edge (mem_univ _) (mem_univ _) (mem_univ _)
          (Or.inr (Instance.anchor i j hij))
      · exact Connected.refl (mem_univ _)
  | some r =>
    cases t with
    | none => simp [topKey] at hkey
    | some l =>
      by_cases he : (r, b) = (l, e)
      · have hr : r = l := congrArg Prod.fst he
        have hb : b = e := congrArg Prod.snd he
        subst l
        subst e
        exact Connected.refl (mem_univ _)
      · exact Connected.edge (mem_univ _) (mem_univ _) (mem_univ _)
          (Or.inl (Instance.link i j r l b e hij he))

lemma connected_univ_iff (hk : 2 ≤ k) (x y : Taxon k p) :
    Connected (Instance k p) univ x y ↔ topKey x = topKey y :=
  ⟨connected_top_key, connected_of_top_key hk⟩

lemma restricted_instance {i : Fin k} {x y z : Taxon k p}
    (hx : x ∈ ownerSet i) (hy : y ∈ ownerSet i) (hz : z ∈ ownerSet i)
    (hR : Instance k p x y z) :
    ∃ j l : Fin p, j ≠ l ∧ x = d i j false ∧ y = d i j true ∧ z = d i l false := by
  have hxo := (mem_ownerSet _ _).mp hx
  have hzo := (mem_ownerSet _ _).mp hz
  cases hR with
  | anchor r s hrs => simp only [a] at hxo hzo; exact False.elim (hrs (hxo.trans hzo.symm))
  | column r j l hjl =>
    simp only [d] at hxo
    subst r
    exact ⟨j, l, hjl, rfl, rfl, rfl⟩
  | link r s j l b e hrs _ =>
    simp only [a, d] at hxo hzo
    exact False.elim (hrs (hxo.trans hzo.symm))

lemma connected_lower_key {i : Fin k} {x y : Taxon k p}
    (h : Connected (Instance k p) (ownerSet i) x y) : lowerKey x = lowerKey y := by
  apply connected_map lowerKey _ h
  intro x hx y hy z hz hR
  obtain ⟨j, l, _, rfl, rfl, rfl⟩ := restricted_instance hx hy hz hR
  rfl

lemma connected_pair (hp : 2 ≤ p) (i : Fin k) (j : Fin p) :
    Connected (Instance k p) (ownerSet i) (d i j false) (d i j true) := by
  obtain ⟨l, hjl⟩ := exists_other hp j
  exact Connected.edge (by simp [d]) (by simp [d]) (by simp [d])
    (Or.inl (Instance.column i j l hjl))

lemma owner_hasTriplet (hp : 2 ≤ p) (i : Fin k) :
    HasTriplet (Instance k p) (ownerSet i) := by
  let j : Fin p := ⟨0, by omega⟩
  obtain ⟨l, hjl⟩ := exists_other hp j
  exact ⟨d i j false, by simp [d], d i j true, by simp [d], d i l false,
    by simp [d], Instance.column i j l hjl⟩

lemma univ_hasTriplet (hk : 2 ≤ k) : HasTriplet (Instance k p) univ := by
  let i : Fin k := ⟨0, by omega⟩
  obtain ⟨h, hih⟩ := exists_other hk i
  exact ⟨a i false, mem_univ _, a i true, mem_univ _, a h false, mem_univ _,
    Instance.anchor i h hih⟩

lemma owner_two (i : Fin k) : 2 ≤ (ownerSet (p := p) i).card :=
  one_lt_card.mpr ⟨a i false, by simp [a], a i true, by simp [a], a_ne i⟩

lemma univ_two (hk : 2 ≤ k) : 2 ≤ (univ : Finset (Taxon k p)).card := by
  let i : Fin k := ⟨0, by omega⟩
  exact one_lt_card.mpr ⟨a i false, mem_univ _, a i true, mem_univ _, a_ne i⟩

end ColorBuild

namespace ColorBuild
open Finset
variable {α : Type*} [DecidableEq α]
lemma clique_card_le {n : ℕ} {U : Finset α} {c : α → ℕ} (rep : Fin n → α)
    (hm : ∀ i, rep i ∈ U) (hi : Function.Injective fun i => c (rep i)) :
    n ≤ (U.image c).card := by
  have hs : univ.image (fun i => c (rep i)) ⊆ U.image c := by
    intro q hq
    rcases mem_image.mp hq with ⟨i, _, rfl⟩
    exact mem_image.mpr ⟨rep i, hm i, rfl⟩
  have h := card_le_card hs
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_fin] using h
end ColorBuild


/-! ## All optimal coloring choices -/

open Finset
namespace ColorBuild
variable {k p : ℕ}

lemma root_canonical_valid (hk : 2 ≤ k) :
    ValidColoring (Instance k p) univ (fun x => x.1.val) := by
  constructor
  · intro x y h
    exact congrArg (fun q : Fin k × Bool => q.1.val) (connected_top_key h)
  · intro x hx y hy z hz hR hn
    cases hR with
    | anchor i h hih => exact fun he => hih (Fin.ext he)
    | column i j l hjl =>
      exact False.elim (hn (connected_of_top_key hk rfl))
    | link i h j l b e hih _ => exact fun he => hih (Fin.ext he)

lemma root_palette_bound (hk : 2 ≤ k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) univ c) : (univ.image c).card ≤ k := by
  apply (hc.2 _ (root_canonical_valid hk)).trans
  calc
    (univ.image fun x : Taxon k p => x.1.val).card ≤ (range k).card := by
      apply card_le_card
      intro q hq
      rcases mem_image.mp hq with ⟨x, _, rfl⟩
      exact mem_range.mpr x.1.isLt
    _ = k := card_range k

lemma root_anchor_injective {c : Taxon k p → ℕ}
    (hc : ValidColoring (Instance k p) univ c) :
    Function.Injective fun i : Fin k => c (a i false) := by
  intro i h he
  by_contra hih
  have hn : ¬Connected (Instance k p) univ (a i false) (a h false) := by
    intro hconn
    exact hih (congrArg Prod.fst (connected_top_key hconn))
  exact hc.2 _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
    (Instance.anchor i h hih) hn he

lemma root_palette (hk : 2 ≤ k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) univ c) :
    univ.image c = univ.image (fun i : Fin k => c (a i false)) :=
  palette_eq (fun i => a i false) (fun _ => mem_univ _) (root_anchor_injective hc.1)
    (root_palette_bound hk hc)

lemma root_color_owner (hk : 2 ≤ k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) univ c) (x : Taxon k p) :
    c x = c (a x.1 false) := by
  rcases x with ⟨i, s, b⟩
  cases s with
  | none => exact hc.1.1 _ _ (connected_of_top_key hk rfl)
  | some j =>
    have hmem : c (d i j b) ∈ univ.image c := mem_image.mpr ⟨d i j b, mem_univ _, rfl⟩
    rw [root_palette hk hc] at hmem
    obtain ⟨h, _, hh⟩ := mem_image.mp hmem
    have hih : i = h := by
      by_contra hne
      have hpair : (j, b) ≠ (j, !b) := by cases b <;> simp
      have hn : ¬Connected (Instance k p) univ (d i j b) (a h false) := by
        intro hconn
        have := congrArg Prod.snd (connected_top_key hconn)
        simp [topKey, a, d] at this
      exact hc.1.2 _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        (Instance.link i h j j b (!b) hne hpair) hn hh.symm
    subst h
    exact hh.symm

lemma root_fiber (hk : 2 ≤ k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) univ c) (i : Fin k) :
    univ.filter (fun x => c x = c (a i false)) = ownerSet i := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_ownerSet]
  rw [root_color_owner hk hc x]
  exact ⟨fun he => root_anchor_injective hc.1 he, fun h => by rw [h]⟩

lemma lower_canonical_valid (i : Fin k) :
    ValidColoring (Instance k p) (ownerSet i) lowerColor := by
  constructor
  · intro x y h
    have he := connected_lower_key h
    rcases x with ⟨ix, sx, bx⟩
    rcases y with ⟨iy, sy, by'⟩
    cases sx <;> cases sy <;> simp_all [lowerKey, lowerColor]
  · intro x hx y hy z hz hR _
    obtain ⟨j, l, hjl, rfl, rfl, rfl⟩ := restricted_instance hx hy hz hR
    exact fun he => hjl (Fin.ext he)

lemma lower_palette_bound (hp : 2 ≤ p) (i : Fin k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) (ownerSet i) c) :
    ((ownerSet i).image c).card ≤ p := by
  apply (hc.2 _ (lower_canonical_valid i)).trans
  calc
    ((ownerSet i).image lowerColor).card ≤ (range p).card := by
      apply card_le_card
      intro q hq
      rcases mem_image.mp hq with ⟨x, _, rfl⟩
      apply mem_range.mpr
      rcases x with ⟨ix, sx, bx⟩
      cases sx with
      | none => simp only [lowerColor]; omega
      | some j => exact j.isLt
    _ = p := card_range p

lemma lower_pair_injective (i : Fin k) {c : Taxon k p → ℕ}
    (hc : ValidColoring (Instance k p) (ownerSet i) c) :
    Function.Injective fun j : Fin p => c (d i j false) := by
  intro j l he
  by_contra hjl
  have hn : ¬Connected (Instance k p) (ownerSet i) (d i j false) (d i l false) := by
    intro hconn
    have := connected_lower_key hconn
    simp only [lowerKey, d, Sum.inr.injEq] at this
    exact hjl this
  exact hc.2 _ (by simp [d]) _ (by simp [d]) _ (by simp [d])
    (Instance.column i j l hjl) hn he

lemma lower_palette (hp : 2 ≤ p) (i : Fin k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) (ownerSet i) c) :
    (ownerSet i).image c = univ.image (fun j : Fin p => c (d i j false)) :=
  palette_eq (fun j => d i j false) (fun _ => by simp [d])
    (lower_pair_injective i hc.1) (lower_palette_bound hp i hc)

lemma lower_fiber_two (hp : 2 ≤ p) (i : Fin k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) (ownerSet i) c)
    {q : ℕ} (hq : q ∈ (ownerSet i).image c) :
    2 ≤ ((ownerSet i).filter fun x => c x = q).card := by
  rw [lower_palette hp i hc] at hq
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  apply one_lt_card.mpr
  refine ⟨d i j false, ?_, d i j true, ?_, d_ne i j⟩
  · exact Finset.mem_filter.mpr ⟨by simp [d], rfl⟩
  · have he := hc.1.1 _ _ (connected_pair hp i j)
    exact Finset.mem_filter.mpr ⟨by simp [d], he.symm⟩

lemma lower_fiber_empty (i : Fin k) {c : Taxon k p → ℕ}
    (hc : ValidColoring (Instance k p) (ownerSet i) c) (q : ℕ) :
    ¬HasTriplet (Instance k p) ((ownerSet i).filter fun x => c x = q) := by
  rintro ⟨x, hx, y, hy, z, hz, hR⟩
  obtain ⟨hxu, hxc⟩ := mem_filter.mp hx
  obtain ⟨hyu, hyc⟩ := mem_filter.mp hy
  obtain ⟨hzu, hzc⟩ := mem_filter.mp hz
  obtain ⟨j, l, hjl, rfl, rfl, rfl⟩ := restricted_instance hxu hyu hzu hR
  have he : c (d i j false) = c (d i l false) := hxc.trans hzc.symm
  exact hjl (lower_pair_injective i hc he)

end ColorBuild


/-! ## Exact operational execution costs -/

open Finset
namespace ColorBuild
variable {k p : ℕ}

lemma root_canonical_minimum (hk : 2 ≤ k) :
    MinimumColoring (Instance k p) univ (fun x => x.1.val) := by
  refine ⟨root_canonical_valid hk, ?_⟩
  intro c hc
  have hle : (univ.image fun x : Taxon k p => x.1.val).card ≤ k := by
    calc
      _ ≤ (range k).card := by
        apply card_le_card
        intro q hq
        obtain ⟨x, _, rfl⟩ := mem_image.mp hq
        exact mem_range.mpr x.1.isLt
      _ = k := card_range k
  exact hle.trans (clique_card_le (fun i : Fin k => a i false)
    (fun _ => mem_univ _) (root_anchor_injective hc))

lemma lower_canonical_minimum (hp : 2 ≤ p) (i : Fin k) :
    MinimumColoring (Instance k p) (ownerSet i) lowerColor := by
  refine ⟨lower_canonical_valid i, ?_⟩
  intro c hc
  have hle : ((ownerSet (p := p) i).image lowerColor).card ≤ p := by
    calc
      _ ≤ (range p).card := by
        apply card_le_card
        intro q hq
        obtain ⟨x, _, rfl⟩ := mem_image.mp hq
        apply mem_range.mpr
        rcases x with ⟨ix, sx, bx⟩
        cases sx with
        | none => simp only [lowerColor]; omega
        | some j => exact j.isLt
      _ = p := card_range p
  exact hle.trans (clique_card_le (fun j : Fin p => d i j false)
    (fun _ => by simp [d]) (lower_pair_injective i hc))

lemma lower_palette_card (hp : 2 ≤ p) (i : Fin k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) (ownerSet i) c) :
    ((ownerSet i).image c).card = p :=
  palette_card (fun j => d i j false) (fun _ => by simp [d])
    (lower_pair_injective i hc.1) (lower_palette_bound hp i hc)

lemma root_palette_card (hk : 2 ≤ k) {c : Taxon k p → ℕ}
    (hc : MinimumColoring (Instance k p) univ c) : (univ.image c).card = k :=
  palette_card (fun i => a i false) (fun _ => mem_univ _) (root_anchor_injective hc.1)
    (root_palette_bound hk hc)

/-- Every legal second-level execution has p+1 internal nodes, irrespective of coloring ties. -/
theorem owner_cost (hp : 2 ≤ p) (i : Fin k) {n : ℕ}
    (h : BuildCost (Instance k p) (ownerSet i) n) : n = p + 1 := by
  cases h with
  | leaf U hcard => have := owner_two (p := p) i; omega
  | star U hcard hempty => exact False.elim (hempty (owner_hasTriplet hp i))
  | branch U c cost hR hc hchildren =>
    have he : ∀ q ∈ (ownerSet i).image c, cost q = 1 := by
      intro q hq
      exact buildCost_empty (lower_fiber_two hp i hc hq) (lower_fiber_empty i hc.1 q)
        (hchildren q hq)
    calc
      1 + ∑ q ∈ (ownerSet i).image c, cost q =
          1 + ∑ q ∈ (ownerSet i).image c, 1 := by congr 1; exact sum_congr rfl he
      _ = p + 1 := by simp [lower_palette_card hp i hc, Nat.add_comm]

lemma owner_execution (hp : 2 ≤ p) (i : Fin k) :
    BuildCost (Instance k p) (ownerSet i) (p + 1) := by
  have hc := lower_canonical_minimum (k := k) hp i
  have h := BuildCost.branch (R := Instance k p) (ownerSet i) lowerColor (fun _ => 1)
    (owner_hasTriplet hp i) hc (fun q hq =>
      BuildCost.star _ (lower_fiber_two hp i hc hq) (lower_fiber_empty i hc.1 q))
  simpa [lower_palette_card hp i hc, Nat.add_comm] using h

/-- Every execution of the specified coloring-augmented BUILD has exactly this cost. -/
theorem every_execution_cost (hk : 2 ≤ k) (hp : 2 ≤ p) {n : ℕ}
    (h : BuildCost (Instance k p) univ n) : n = 1 + k * (p + 1) := by
  cases h with
  | leaf U hcard => have := univ_two (p := p) hk; omega
  | star U hcard hempty => exact False.elim (hempty (univ_hasTriplet (p := p) hk))
  | branch U c cost hR hc hchildren =>
    have he : ∀ q ∈ univ.image c, cost q = p + 1 := by
      intro q hq
      rw [root_palette hk hc] at hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      have hchild := hchildren (c (a i false)) (mem_image.mpr ⟨a i false, mem_univ _, rfl⟩)
      rw [root_fiber hk hc i] at hchild
      exact owner_cost hp i hchild
    calc
      1 + ∑ q ∈ univ.image c, cost q = 1 + ∑ q ∈ univ.image c, (p + 1) := by
        congr 1
        exact sum_congr rfl he
      _ = 1 + k * (p + 1) := by simp [root_palette_card hk hc]

/-- The family admits completed executions; the universal cost result is nonvacuous. -/
theorem execution_exists (hk : 2 ≤ k) (hp : 2 ≤ p) :
    BuildCost (Instance k p) univ (1 + k * (p + 1)) := by
  have hc := root_canonical_minimum (p := p) hk
  have hb : ∀ q ∈ univ.image (fun x : Taxon k p => x.1.val),
      BuildCost (Instance k p) (univ.filter fun x => x.1.val = q) (p + 1) := by
    intro q hq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hq
    have hset : (univ.filter fun y : Taxon k p => y.1.val = x.1.val) =
        ownerSet x.1 := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_ownerSet]
      exact ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    exact hset.symm ▸ owner_execution hp x.1
  have h := BuildCost.branch (R := Instance k p) univ (fun x => x.1.val) (fun _ => p + 1)
    (univ_hasTriplet hk) hc hb
  simpa [root_palette_card hk hc] using h

end ColorBuild


/-! ## The explicit comparison hierarchy -/

open Finset
namespace ColorBuild
variable {k p : ℕ}

@[simp] lemma mem_anchorSet (i : Fin k) (x : Taxon k p) :
    x ∈ anchorSet i ↔ x = a i false ∨ x = a i true := by simp [anchorSet]

@[simp] lemma mem_cargoSet (x : Taxon k p) :
    x ∈ cargoSet k p ↔ x.2.1.isSome = true := by simp [cargoSet]

@[simp] lemma mem_columnSet (j : Fin p) (x : Taxon k p) :
    x ∈ columnSet j ↔ x.2.1 = some j := by simp [columnSet]

lemma anchor_card (i : Fin k) : (anchorSet (p := p) i).card = 2 := by simp [anchorSet]

lemma column_two (hk : 2 ≤ k) (j : Fin p) : 2 ≤ (columnSet (k := k) j).card := by
  let i : Fin k := ⟨0, by omega⟩
  exact one_lt_card.mpr ⟨d i j false, by simp [d], d i j true, by simp [d], d_ne i j⟩

lemma cargo_two (hk : 2 ≤ k) (hp : 2 ≤ p) : 2 ≤ (cargoSet k p).card := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin p := ⟨0, by omega⟩
  exact one_lt_card.mpr ⟨d i j false, by simp [d], d i j true, by simp [d], d_ne i j⟩

lemma column_subset_cargo (j : Fin p) : columnSet (k := k) j ⊆ cargoSet k p := by
  intro x hx
  rw [mem_cargoSet, (mem_columnSet _ _).mp hx]
  rfl

lemma anchors_disjoint {i h : Fin k} (hih : i ≠ h) :
    Disjoint (anchorSet (p := p) i) (anchorSet h) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases (mem_anchorSet _ _).mp hx with rfl | rfl <;>
    rcases (mem_anchorSet _ _).mp hy with he | he <;>
    exact hih (congrArg Prod.fst he)

lemma anchor_cargo_disjoint (i : Fin k) :
    Disjoint (anchorSet i) (cargoSet k p) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases (mem_anchorSet _ _).mp hx with rfl | rfl <;> simpa [a] using hy

lemma columns_disjoint {j l : Fin p} (hjl : j ≠ l) :
    Disjoint (columnSet (k := k) j) (columnSet l) := by
  apply disjoint_left.mpr
  intro x hx hy
  have he := (mem_columnSet _ _).mp hx
  have hf := (mem_columnSet _ _).mp hy
  exact hjl (Option.some.inj (he.symm.trans hf))

lemma mem_competitor (C : Finset (Taxon k p)) : C ∈ competitor k p ↔
    C = univ ∨ C = cargoSet k p ∨
      (∃ i : Fin k, C = anchorSet i) ∨ (∃ j : Fin p, C = columnSet j) := by
  simp only [competitor, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
  constructor
  · rintro (((h | h) | ⟨i, h⟩) | ⟨j, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, h.symm⟩))
  · rintro (h | h | ⟨i, h⟩ | ⟨j, h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨i, h.symm⟩)
    · exact Or.inr ⟨j, h.symm⟩

/-- An actual rooted phylogenetic hierarchy witnessing the small feasible solution. -/
theorem competitor_is_tree (hk : 2 ≤ k) (hp : 2 ≤ p) :
    IsPhyloHierarchy univ (competitor k p) := by
  refine ⟨(mem_competitor _).mpr (Or.inl rfl), ?_, ?_⟩
  · intro C hC
    refine ⟨subset_univ C, ?_⟩
    rcases (mem_competitor C).mp hC with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact univ_two hk
    · exact cargo_two hk hp
    · exact (anchor_card i).ge
    · exact column_two hk j
  · intro C hC D hD
    rcases (mem_competitor C).mp hC with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr (Or.inl (subset_univ D))
    · rcases (mem_competitor D).mp hD with rfl | rfl | ⟨h, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl (subset_univ _)
      · exact Or.inl (Subset.refl _)
      · exact Or.inr (Or.inr (anchor_cargo_disjoint h).symm)
      · exact Or.inr (Or.inl (column_subset_cargo l))
    · rcases (mem_competitor D).mp hD with rfl | rfl | ⟨h, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl (subset_univ _)
      · exact Or.inr (Or.inr (anchor_cargo_disjoint i))
      · by_cases he : i = h
        · subst h; exact Or.inl (Subset.refl _)
        · exact Or.inr (Or.inr (anchors_disjoint he))
      · exact Or.inr (Or.inr ((anchor_cargo_disjoint i).mono_right (column_subset_cargo l)))
    · rcases (mem_competitor D).mp hD with rfl | rfl | ⟨h, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl (subset_univ _)
      · exact Or.inl (column_subset_cargo j)
      · exact Or.inr (Or.inr (((anchor_cargo_disjoint h).mono_right (column_subset_cargo j)).symm))
      · by_cases he : j = l
        · subst l; exact Or.inl (Subset.refl _)
        · exact Or.inr (Or.inr (columns_disjoint he))

/-- Every input triplet is displayed by the explicit competing tree. -/
theorem competitor_consistent : Consistent (Instance k p) (competitor k p) := by
  intro x y z hR
  cases hR with
  | anchor i h hih =>
    refine ⟨anchorSet i, (mem_competitor _).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), ?_⟩
    simp [a, hih, hih.symm]
  | column i j l hjl =>
    refine ⟨columnSet j, (mem_competitor _).mpr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))), ?_⟩
    simp [d, hjl, hjl.symm]
  | link i h j l b e hih hpair =>
    refine ⟨cargoSet k p, (mem_competitor _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    simp [a, d]

/-- The comparison uses at most k+p+2 internal nodes. -/
theorem competitor_card_le : (competitor k p).card ≤ k + p + 2 := by
  have h₁ := card_union_le ({univ, cargoSet k p})
    (univ.image fun i : Fin k => anchorSet (p := p) i)
  have h₂ := card_union_le
    ({univ, cargoSet k p} ∪ (univ.image fun i : Fin k => anchorSet (p := p) i))
    (univ.image fun j : Fin p => columnSet (k := k) j)
  have h₃ : ({univ, cargoSet k p} : Finset (Finset (Taxon k p))).card ≤ 2 := card_le_two
  have h₄ := card_image_le (s := univ) (f := fun i : Fin k => anchorSet (p := p) i)
  have h₅ := card_image_le (s := univ) (f := fun j : Fin p => columnSet (k := k) j)
  simp only [card_univ, Fintype.card_fin] at h₄ h₅
  unfold competitor
  omega

/-- Exact number of input leaves; no fixed-size restriction is imposed. -/
theorem taxon_card : Fintype.card (Taxon k p) = 2 * k * (p + 1) := by
  simp only [Taxon, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool]
  ac_rfl

end ColorBuild
