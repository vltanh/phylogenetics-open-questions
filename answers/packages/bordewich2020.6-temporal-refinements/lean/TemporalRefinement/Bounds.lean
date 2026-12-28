module

public import TemporalRefinement.Lanes
public import TemporalRefinement.Shape
public import TemporalRefinement.Fans

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


def support (U : Row) (x : ℕ) := U.filter fun C => x ∈ C

theorem in_support : C ∈ support u x ↔ C ∈ u ∧ x ∈ C := mem_filter

def attached (u : Row) (a y : ℕ) : Prop := ∀ C ∈ u, y ∈ C → a ∈ C

theorem comparable_support {a : ℕ} (hu : RowOk X u) (hy : attached u a y)
    (hz : attached u a z) :
    support u y ⊆ support u z ∨ support u z ⊆ support u y := by
  by_cases hh : support u y ⊆ support u z
  · exact Or.inl hh
  obtain ⟨C,hC,hC'⟩ := not_subset.mp hh
  obtain ⟨hc,hyc⟩ := in_support.mp hC
  have hzc : z ∉ C := fun he => hC' (in_support.mpr ⟨hc,he⟩)
  right
  intro D hD
  obtain ⟨hd,hzd⟩ := in_support.mp hD
  refine in_support.mpr ⟨hd,?_⟩
  rcases hu.2 C hc D hd with he | he | he
  · exact (disjoint_left.mp he (hy C hc hyc) (hz D hd hzd)).elim
  · exact he hyc
  exact (hzc (he hzd)).elim

/-- Extremal signatures cover all possible co-parents in a group attached to one marker. -/
theorem class_bound {a d : ℕ} {Y : Finset ℕ} (hu : RowOk P.taxa u) (hw : Width P d)
    (ha : ∀ y ∈ Y, attached u a y)
    (hs : ∀ y ∈ Y, y ∈ P.taxa ∧ ∃ t ∈ P.rows, t ⊆ u ∧ sib t x y) :
    Y.card ≤ 2*d := by
  let L := Y.filter fun y => ∃ C ∈ u, y ∈ C ∧ x ∉ C
  have lo : L.card ≤ d := by
    rcases L.eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨y,hy,hmax⟩ := exists_max_image L (fun j => (support u j).card) he
    have hy' := (mem_filter.mp hy).1
    obtain ⟨_,t,ht,htu,hxy⟩ := hs y hy'
    refine (card_le_card ?_).trans (sib_class_bound hw ht x)
    intro z hz
    obtain ⟨hz',B,hB,hzB,hxB⟩ := mem_filter.mp hz
    have hzy : support u z ⊆ support u y := by
      rcases comparable_support hu (ha y hy') (ha z hz') with hl | hl
      · exact (eq_of_subset_of_card_le hl (hmax z hz)).ge
      exact hl
    refine mem_filter.mpr ⟨(hs z hz').1,?_⟩
    intro C hC
    have hCu := htu hC
    constructor
    · intro hxc
      have hyc := (hxy C hC).mp hxc
      rcases hu.2 B hB C hCu with hd | hd | hd
      · exact (disjoint_left.mp hd (ha z hz' B hB hzB) (ha y hy' C hCu hyc)).elim
      · exact hd hzB
      exact (hxB (hd hxc)).elim
    · intro hzc
      exact (hxy C hC).mpr (in_support.mp (hzy (in_support.mpr ⟨hCu,hzc⟩))).2
  have hi : (Y \ L).card ≤ d := by
    rcases (Y \ L).eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨y,hy,hmin⟩ := exists_min_image (Y \ L) (fun j => (support u j).card) he
    have hy' := (mem_sdiff.mp hy).1
    obtain ⟨_,t,ht,htu,hxy⟩ := hs y hy'
    refine (card_le_card ?_).trans (sib_class_bound hw ht x)
    intro z hz
    obtain ⟨hz',hzL⟩ := mem_sdiff.mp hz
    have hyz : support u y ⊆ support u z := by
      rcases comparable_support hu (ha y hy') (ha z hz') with hl | hl
      · exact hl
      exact (eq_of_subset_of_card_le hl (hmin z hz)).ge
    refine mem_filter.mpr ⟨(hs z hz').1,?_⟩
    intro C hC
    have hCu := htu hC
    constructor
    · intro hxc
      exact (in_support.mp (hyz (in_support.mpr ⟨hCu,(hxy C hC).mp hxc⟩))).2
    · intro hzc
      by_contra hn
      exact hzL (mem_filter.mpr ⟨hz',C,hCu,hzc,hn⟩)
  have hsum := card_sdiff_add_card_eq_card (show L ⊆ Y from filter_subset _ _)
  omega

def active (P : Profile) (u : Row) : Row :=
  u ∩ P.rows.biUnion id

theorem trace_groups (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (hf : Feasible m P k) (hs : Plays m P k) :
    ∃ U A, Traced P U A ∧ U.card ≤ 2^k ∧ A.card ≤ 3*k := by
  obtain ⟨A,hA,hall⟩ := marker_sets hp hs
  obtain ⟨G,hg,hk,hf⟩ := hf
  let make (S : Finset Arc) := active P (clades G S P.taxa)
  refine ⟨(allSwitchings G).image make,A,⟨?_,?_⟩,card_image_le.trans
    ((switching_count_valid hg).trans (Nat.pow_le_pow_right (by decide) hk)),hA⟩
  · intro t ht
    obtain ⟨S,hS,hct⟩ := hf t ht
    have hmem : S ∈ allSwitchings G := mem_filter.mpr ⟨mem_powerset.mpr hS.1,hS⟩
    refine ⟨_,mem_image_of_mem make hmem,fun C hc => mem_inter.mpr ⟨hct hc,?_⟩⟩
    exact mem_biUnion.mpr ⟨t,ht,hc⟩
  intro u hu
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
  have hg' : RowOk P.taxa (clades G S P.taxa) :=
    trees_ok (from_valid hg).toBase (mem_filter.mp hS).2
  refine ⟨⟨fun C hc => hg'.1 C (mem_inter.mp hc).1,fun C hc D hd =>
    hg'.2 C (mem_inter.mp hc).1 D (mem_inter.mp hd).1⟩,?_⟩
  intro C hc
  have ex : ∃ t ∈ P.rows, C ∈ insert P.taxa t ∧ 2 ≤ C.card := by
    rcases mem_insert.mp hc with he | he
    · obtain ⟨t,ht⟩ := hp.2.1
      exact ⟨t,ht,mem_insert.mpr (Or.inl he),he.symm ▸ hn⟩
    obtain ⟨t,ht,hCt⟩ := mem_biUnion.mp (mem_inter.mp he).2
    exact ⟨t,ht,mem_insert_of_mem hCt,((hp.2.2 t ht).1 C hCt).2.1⟩
  obtain ⟨t,ht,hCt,hs⟩ := ex
  obtain ⟨B,hBA,_,hmark⟩ := hall t ht
  rcases hmark C hCt hs with ⟨a,ha,hb⟩ | ⟨i,_,j,_,hij⟩
  · exact ⟨a,ha,hBA hb⟩
  exact (hr _ _ hij).elim

end TemporalRefinement
