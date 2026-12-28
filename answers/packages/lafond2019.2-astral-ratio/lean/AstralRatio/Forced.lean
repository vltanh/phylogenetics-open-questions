module

public import AstralRatio.Profile

@[expose] public section

namespace AstralRatio

variable {k H M : ℕ}

def singletonPick {n : ℕ} (x : Fin n) : Pick n 1 := ⟨{x}, by simp⟩
def emptyPick (n : ℕ) : Pick n 0 := ⟨∅, by simp⟩
def pairPick {n : ℕ} (x y : Fin n) (hxy : x ≠ y) : Pick n 2 :=
  ⟨{x, y}, by simp [hxy]⟩

def singleSupport (i : Fin k) (z : ForcedSingle H M) : Support k H M :=
  ⟨⟨(1, 1, 1, 1), by decide⟩,
    singletonPick i, singletonPick z.1, singletonPick z.2.1, singletonPick z.2.2⟩

def doubleSupport (i : Fin k) (z : ForcedDouble k M i) : Support k H M :=
  ⟨⟨(2, 0, 1, 1), by decide⟩,
    pairPick i z.1.1 (Ne.symm z.1.2), emptyPick H,
    singletonPick z.2.1, singletonPick z.2.2⟩

theorem support_ext (q r : Support k H M)
    (hp : pSet q = pSet r) (hb : bSet q = bSet r)
    (hc : cSet q = cSet r) (hd : dSet q = dSet r) : q = r := by
  have hv : q.1 = r.1 := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (by simpa using congrArg Finset.card hp)
    · apply Prod.ext
      · exact Fin.ext (by simpa using congrArg Finset.card hb)
      · exact Prod.ext (Fin.ext (by simpa using congrArg Finset.card hc))
          (Fin.ext (by simpa using congrArg Finset.card hd))
  rcases q with ⟨v, p, b, c, d⟩
  rcases r with ⟨w, p', b', c', d'⟩
  dsimp at hv
  cases hv
  refine congrArg (Sigma.mk v) ?_
  exact Prod.ext (Subtype.ext hp) (Prod.ext (Subtype.ext hb)
    (Prod.ext (Subtype.ext hc) (Subtype.ext hd)))

theorem singleSupport_injective (i : Fin k) :
    Function.Injective (singleSupport (H := H) (M := M) i) := by
  intro x y h
  have hb := congrArg bSet h
  have hc := congrArg cSet h
  have hd := congrArg dSet h
  simp only [singleSupport, singletonPick, bSet, cSet, dSet,
    Finset.singleton_inj] at hb hc hd
  exact Prod.ext hb (Prod.ext hc hd)

theorem doubleSupport_injective (i : Fin k) :
    Function.Injective (doubleSupport (H := H) (M := M) i) := by
  intro x y h
  have hp : ({i, x.1.1} : Finset (Fin k)) = {i, y.1.1} := congrArg pSet h
  have hj : x.1.1 = y.1.1 := by
    have hm : x.1.1 ∈ ({i, y.1.1} : Finset (Fin k)) := by
      rw [← hp]
      simp
    simpa [x.1.2] using hm
  have hc := congrArg cSet h
  have hd := congrArg dSet h
  simp only [doubleSupport, singletonPick, cSet, dSet, Finset.singleton_inj] at hc hd
  exact Prod.ext (Subtype.ext hj) (Prod.ext hc hd)

def forcedSingles (i : Fin k) : Finset (Support k H M) :=
  Finset.univ.image (singleSupport i)
def forcedDoubles (i : Fin k) : Finset (Support k H M) :=
  Finset.univ.image (doubleSupport i)

theorem forcedSingles_card (i : Fin k) : (forcedSingles (H := H) (M := M) i).card = H*M^2 := by
  have h : (Finset.univ.image (singleSupport (H := H) (M := M) i)).card =
      (Finset.univ : Finset (ForcedSingle H M)).card :=
    Finset.card_image_iff.mpr (singleSupport_injective (H := H) (M := M) i).injOn
  simpa only [forcedSingles, Finset.card_univ, forced_single_card] using h

theorem forcedDoubles_card (i : Fin k) : (forcedDoubles (H := H) (M := M) i).card = (k-1)*M^2 := by
  have h : (Finset.univ.image (doubleSupport (H := H) (M := M) i)).card =
      (Finset.univ : Finset (ForcedDouble k M i)).card :=
    Finset.card_image_iff.mpr (doubleSupport_injective (H := H) (M := M) i).injOn
  simpa only [forcedDoubles, Finset.card_univ, forced_double_card] using h

theorem forced_disjoint (i : Fin k) :
    Disjoint (forcedSingles (H := H) (M := M) i) (forcedDoubles i) := by
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hq'
  have hp := congrArg (fun q : Support k H M => (pSet q).card) hy
  simp only [pSet_card] at hp
  change 2 = 1 at hp
  omega

@[simp] theorem singleSupport_errors (i : Fin k) (z : ForcedSingle H M) :
    supportErrors k H M (singleSupport i z) = 1 := by
  norm_num [supportErrors, singleSupport, distributionErrors]

@[simp] theorem doubleSupport_errors (i : Fin k) (z : ForcedDouble k M i) :
    supportErrors k H M (doubleSupport (H := H) i z) = 2 := by
  norm_num [supportErrors, doubleSupport, distributionErrors]

theorem forcedSingles_errors (i : Fin k) (q : Support k H M) (hq : q ∈ forcedSingles i) :
    supportErrors k H M q = 1 := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
  exact singleSupport_errors i z

theorem forcedDoubles_errors (i : Fin k) (q : Support k H M) (hq : q ∈ forcedDoubles i) :
    supportErrors k H M q = 2 := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq
  exact doubleSupport_errors i z

theorem mem_forced_iff (i : Fin k) (q : Support k H M) :
    q ∈ forcedSingles i ∪ forcedDoubles i ↔
      i ∈ pSet q ∧ (aCount q).val = 2 ∧
        q.1.1.2.2.1.val = 1 ∧ q.1.1.2.2.2.val = 1 := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
      simp [singleSupport, pSet, singletonPick, aCount]
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
      simp [doubleSupport, pSet, pairPick, aCount]
  · rintro ⟨hi, ha, hc, hd⟩
    have hp : 1 ≤ (pSet q).card := Finset.card_pos.mpr ⟨i, hi⟩
    have hs := q.1.2
    have ha' : (pSet q).card + (bSet q).card = 2 := by simpa [aCount] using ha
    have hc' : (cSet q).card = 1 := by simpa using hc
    have hd' : (dSet q).card = 1 := by simpa using hd
    obtain ⟨c, hcset⟩ := Finset.card_eq_one.mp hc'
    obtain ⟨d, hdset⟩ := Finset.card_eq_one.mp hd'
    by_cases hp1 : (pSet q).card = 1
    · obtain ⟨p, hpset⟩ := Finset.card_eq_one.mp hp1
      have hip : i = p := by simpa [hpset] using hi
      subst p
      have hb1 : (bSet q).card = 1 := by omega
      obtain ⟨b, hbset⟩ := Finset.card_eq_one.mp hb1
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(b,c,d), Finset.mem_univ _, ?_⟩
      symm
      apply support_ext
      · simpa [singleSupport, singletonPick, pSet] using hpset
      · simpa [singleSupport, singletonPick, bSet] using hbset
      · simpa [singleSupport, singletonPick, cSet] using hcset
      · simpa [singleSupport, singletonPick, dSet] using hdset
    · have hp2 : (pSet q).card = 2 := by omega
      have hb0 : bSet q = ∅ := Finset.card_eq_zero.mp (by omega)
      have herase : ((pSet q).erase i).card = 1 := by
        rw [Finset.card_erase_of_mem hi, hp2]
      obtain ⟨j, hjset⟩ := Finset.card_eq_one.mp herase
      have hjmem : j ∈ (pSet q).erase i := by simp [hjset]
      have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
      have hpset : pSet q = {i,j} := by
        rw [← Finset.insert_erase hi, hjset]
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(⟨j,hji⟩,c,d), Finset.mem_univ _, ?_⟩
      symm
      apply support_ext
      · simpa [doubleSupport, pairPick, pSet] using hpset
      · simpa [doubleSupport, emptyPick, bSet] using hb0
      · simpa [doubleSupport, singletonPick, cSet] using hcset
      · simpa [doubleSupport, singletonPick, dSet] using hdset

theorem position_first (q : Support k H M) (i₀ : Fin k) (h₀ : i₀.val = 0)
    (hi : i₀ ∈ pSet q) : position q i₀ = some 0 := by
  have hn : (pSet q).Nonempty := ⟨i₀, hi⟩
  have hlen : 0 < (selectedList q).length := by
    rw [selected_length, ← pSet_card]
    exact Finset.card_pos.mpr hn
  have hsorted : List.Pairwise (· ≤ ·) (selectedList q) :=
    Finset.pairwise_sort (pSet q) (· ≤ ·)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((selected_mem q i₀).mpr hi)
  have hfirst := hsorted.rel_get_of_le (a := ⟨0, hlen⟩) (b := j) (Nat.zero_le j.val)
  rw [hj] at hfirst
  apply (position_get q i₀ 0).mpr
  change (selectedList q)[0]? = some i₀
  refine List.getElem?_eq_some_iff.mpr ⟨hlen, Fin.ext ?_⟩
  exact Nat.le_antisymm hfirst (by rw [h₀]; exact Nat.zero_le _)

theorem first_ballot_changes (q : Support k H M) (i₀ : Fin k) (h₀ : i₀.val = 0) :
    ballot q i₀ ≠ truth q ↔ q ∈ forcedSingles i₀ ∪ forcedDoubles i₀ := by
  rw [mem_forced_iff]
  by_cases hi : i₀ ∈ pSet q
  · have hp := position_first q i₀ h₀ hi
    have hpa : 1 ≤ (aCount q).val := by
      have hpc := Finset.card_pos.mpr (show (pSet q).Nonempty from ⟨i₀,hi⟩)
      simp only [pSet_card] at hpc
      dsimp [aCount]
      omega
    have hchart := first_mover_chart (aCount q) q.1.1.2.2.1 (outgroupPresent q)
      (support_diagram_valid q) hpa
    have hs := q.1.2
    unfold countTotal at hs
    simp only [ballot, hp, truth]
    rw [hchart]
    constructor
    · rintro ⟨ha,hc⟩
      exact ⟨hi,ha,hc,by dsimp [aCount] at ha; omega⟩
    · rintro ⟨_,ha,hc,_⟩
      exact ⟨ha,hc⟩
  · have hp := (position_none q i₀).mpr hi
    simp [ballot, hp, hi]

end AstralRatio
