module
public import GuideQuartet.GroupTrees

@[expose] public section
namespace GuideQuartet
open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem groupSite_in_group (g : ℕ) (pattern : Fin 4) {i : ℕ} (hi : i < 4) :
    groupSite g pattern (4*g+i) = localState pattern i := by
  have hd : (4*g+i)/4 = g := by omega
  simp [groupSite, hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

@[simp] theorem groupSite_at_start (g : ℕ) (p : Fin 4) :
    groupSite g p (4*g) = localState p 0 := by
  simpa using groupSite_in_group g p (i := 0) (by decide)

theorem groupSite_other_group (g : ℕ) (pattern : Fin 4) {i : ℕ} (hi : i/4 ≠ g) :
    groupSite g pattern i = false := by
  simp [groupSite, hi]

theorem groupData_sum {A : Type*} [AddCommMonoid A] (m k : ℕ) (F : Site → A) :
    ((groupData m k).map F).sum =
      ∑ g ∈ range m, ∑ p : Fin 4, siteCopies k p • F (groupSite g p) := by
  induction m with
  | zero => simp [groupData]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    simp only [groupData]
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append]
    congr 1
    simp [List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, Fin.sum_univ_four, siteCopies, add_assoc]

theorem fitch_group_outside (q : ℕ → Tree) (hq : ∀ g, leaves (q g) = groupBlock g)
    (g u : ℕ) (hne : u ≠ g) (p : Fin 4) : fitch (groupSite g p) (q u) = ({false}, 0) := by
  apply fitch_of_constant
  intro i hi
  rw [hq, mem_groupBlock] at hi
  exact groupSite_other_group g p (hi.trans_ne hne)

theorem fitch_group_indicator (q : ℕ → Tree) (hq : ∀ g, leaves (q g) = groupBlock g)
    (g : ℕ) : fitch (groupSite g 0) (q g) = ({true}, 0) := by
  apply fitch_of_constant
  intro i hi
  rw [hq, mem_groupBlock] at hi
  simp [groupSite, localState, hi]

theorem fitch_wrong_local (g : ℕ) (p : Fin 4) :
    false ∈ (fitch (groupSite g p) (wrongGroup g)).1 ∨ p = 0 := by
  fin_cases p <;>
    norm_num [wrongGroup, groupLeaf, fitch, groupSite_in_group, groupSite_at_start, localState]

theorem fitch_wrong_cost (g : ℕ) (p : Fin 4) :
    (fitch (groupSite g p) (wrongGroup g)).2 =
      if p = 0 then 0 else if p = 1 then 2 else 1 := by
  fin_cases p <;>
    norm_num [wrongGroup, groupLeaf, fitch, groupSite_in_group, groupSite_at_start, localState]

theorem fitch_balanced_local (g : ℕ) (p : Fin 4) (h : Shape) :
    false ∈ (fitch (groupSite g p) (balancedGroup g h)).1 ∨ p = 0 := by
  fin_cases h <;> fin_cases p <;>
    norm_num [balancedGroup, groupLeaf, fitch, groupSite_in_group, groupSite_at_start, localState]

theorem fitch_balanced_cost (g : ℕ) (p : Fin 4) (h : Shape) :
    (fitch (groupSite g p) (balancedGroup g h)).2 =
      if p = 0 then 0 else if p = 1 ∧ h ≠ 0 then 2 else 1 := by
  fin_cases h <;> fin_cases p <;>
    norm_num [balancedGroup, groupLeaf, fitch, groupSite_in_group, groupSite_at_start, localState]

theorem combineGroups_fitch_sum (q : ℕ → Tree) (site : Site) (m : ℕ) (hm : 0 < m)
    (hzero : ∀ g < m, false ∈ (fitch site (q g)).1) :
    false ∈ (fitch site (combineGroups q m)).1 ∧
       (fitch site (combineGroups q m)).2 = ∑ g ∈ range m, (fitch site (q g)).2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [combineGroups] using hzero 0 (by omega)
    | succ m =>
      obtain ⟨ha, hc⟩ := ih (by omega) (fun g hg => hzero g (by omega))
      have hb := hzero (m+1) (by omega)
      have hn : ((fitch site (combineGroups q (m+1))).1 ∩
          (fitch site (q (m+1))).1).Nonempty := ⟨false, mem_inter.mpr ⟨ha, hb⟩⟩
      simp [combineGroups, fitch, hn, ha, hb, sum_range_succ, hc]

theorem combineGroups_fitch_private (q : ℕ → Tree) (hq : ∀ u, leaves (q u) = groupBlock u)
    (m g : ℕ) (hm : 0 < m) (hg : g < m) (p : Fin 4)
    (hf : false ∈ (fitch (groupSite g p) (q g)).1) :
    (fitch (groupSite g p) (combineGroups q m)).2 = (fitch (groupSite g p) (q g)).2 := by
  have allFalse (u : ℕ) (_ : u < m) : false ∈ (fitch (groupSite g p) (q u)).1 := by
    by_cases h : u = g
    · simpa [h] using hf
    · simp [fitch_group_outside q hq g u h p]
  rw [(combineGroups_fitch_sum q _ m hm allFalse).2]
  rw [sum_eq_single g]
  · intro u _ hu
    simp [fitch_group_outside q hq g u hu p]
  · simp [hg]

theorem combineGroups_fitch_indicator (q : ℕ → Tree)
    (hq : ∀ u, leaves (q u) = groupBlock u) (m g : ℕ) (hg : g < m) :
    (fitch (groupSite g 0) (combineGroups q m)).2 = (if m = 1 then 0 else 1) ∧
      (false ∈ (fitch (groupSite g 0) (combineGroups q m)).1 ↔ m ≠ 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have he : g = 0 := by omega
      subst g
      simp [combineGroups, fitch_group_indicator q hq]
    | succ m =>
      by_cases he : g = m+1
      · subst g
        have hc : fitch (groupSite (m+1) 0) (combineGroups q (m+1)) = ({false}, 0) := by
          apply fitch_of_constant
          intro i hi
          rw [leaves_combineGroups q hq (m+1) (by omega), mem_range] at hi
          exact groupSite_other_group _ _ (by omega)
        simp [combineGroups, fitch, hc, fitch_group_indicator q hq]
      · have hp : g < m+1 := by omega
        have hlast := fitch_group_outside q hq g (m+1) (Ne.symm he) 0
        cases m with
        | zero =>
          have hg0 : g = 0 := by omega
          subst g
          simp [combineGroups, fitch, hlast, fitch_group_indicator q hq]
        | succ m =>
          obtain ⟨hc, hmem⟩ := ih hp
          have hasFalse := hmem.mpr (by omega)
          have hinter := inter_singleton_of_mem hasFalse
          rw [combineGroups]
          simp [fitch, hlast, hinter, hc]

def wrongGuide (m : ℕ) : Tree := combineGroups wrongGroup m

def balancedGuide (m : ℕ) (shape : ℕ → Shape) : Tree :=
  combineGroups (fun g => balancedGroup g (shape g)) m

theorem wrongGuide_site_cost (m g : ℕ) (hg : g < m) (p : Fin 4) :
    (fitch (groupSite g p) (wrongGuide m)).2 =
      if p = 0 then (if m = 1 then 0 else 1) else if p = 1 then 2 else 1 := by
  by_cases hp : p = 0
  · subst p
    simpa [wrongGuide] using (combineGroups_fitch_indicator _ leaves_wrongGroup m g hg).1
  · unfold wrongGuide
    rw [combineGroups_fitch_private wrongGroup leaves_wrongGroup m g (by omega) hg p
      ((fitch_wrong_local g p).resolve_right hp), fitch_wrong_cost]
    simp [hp]

theorem balancedGuide_site_cost (m g : ℕ) (hg : g < m) (p : Fin 4) (shape : ℕ → Shape) :
    (fitch (groupSite g p) (balancedGuide m shape)).2 =
      if p = 0 then (if m = 1 then 0 else 1) else if p = 1 ∧ shape g ≠ 0 then 2 else 1 := by
  by_cases hp : p = 0
  · subst p
    simpa [balancedGuide] using
      (combineGroups_fitch_indicator _ (fun u => leaves_balancedGroup u (shape u)) m g hg).1
  · unfold balancedGuide
    rw [combineGroups_fitch_private _ (fun u => leaves_balancedGroup u (shape u))
      m g (by omega) hg p ((fitch_balanced_local g p (shape g)).resolve_right hp),
      fitch_balanced_cost]
    simp [hp]

theorem groupSite_nonconstant (m g : ℕ) (hg : g < m) (p : Fin 4) (hn : ¬(p = 0 ∧ m = 1)) :
    ∃ i ∈ range (4*m), ∃ j ∈ range (4*m), groupSite g p i = false ∧ groupSite g p j = true := by
  have memIndex (i : ℕ) (hi : i < 4) : 4*g+i ∈ range (4*m) := by
    rw [mem_range]
    omega
  fin_cases p
  · have hm : m ≠ 1 := fun h => hn ⟨rfl, h⟩
    let u := if g = 0 then 1 else 0
    have hne : u ≠ g := by dsimp [u]; split_ifs <;> omega
    have hu : u < m := by dsimp [u]; split_ifs <;> omega
    refine ⟨4*u, by rw [mem_range]; omega, 4*g+0, memIndex 0 (by decide), ?_, ?_⟩
    · exact groupSite_other_group g 0 (by omega)
    · simp [groupSite_in_group, localState]
  · exact ⟨4*g+2, memIndex 2 (by decide), 4*g+0, memIndex 0 (by decide),
      by simp [groupSite_in_group, localState], by simp [groupSite_in_group, localState]⟩
  · exact ⟨4*g+0, memIndex 0 (by decide), 4*g+1, memIndex 1 (by decide),
      by simp [groupSite_in_group, localState], by simp [groupSite_in_group, localState]⟩
  · exact ⟨4*g+0, memIndex 0 (by decide), 4*g+3, memIndex 3 (by decide),
      by simp [groupSite_in_group, localState], by simp [groupSite_in_group, localState]⟩

theorem fitch_site_lower (m g : ℕ) (t : Tree) (ht : leaves t = range (4*m)) (hg : g < m)
    (p : Fin 4) :
    (if p = 0 ∧ m = 1 then 0 else 1) ≤ (fitch (groupSite g p) t).2 := by
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨i, hi, j, hj, hfi, hfj⟩ := groupSite_nonconstant m g hg p h
    exact fitch_pos_of_different _ t (ht.symm ▸ hi) (ht.symm ▸ hj) (by simp [hfi, hfj])

def groupMinimum (m k : ℕ) : ℕ :=
  (3*k+3) * (if m = 1 then 0 else 1) + k + 2*(k+1)

theorem wrongGuide_length (m k : ℕ) : groupLength m k (wrongGuide m) =
    m * groupMinimum m k + m*k := by
  rw [groupLength, groupData_sum]
  have he : ∀ g ∈ range m, (∑ p : Fin 4, siteCopies k p • (fitch (groupSite g p) (wrongGuide m)).2) =
      groupMinimum m k + k := by
    intro g hg
    rw [Fin.sum_univ_four]
    simp [wrongGuide_site_cost m g (mem_range.mp hg), siteCopies, groupMinimum]
    ring
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul, Nat.mul_add]
  simp

theorem balancedGuide_length (m k : ℕ) (shape : ℕ → Shape) :
    groupLength m k (balancedGuide m shape) =
      m * groupMinimum m k + ∑ g ∈ range m, (if shape g = 0 then 0 else k) := by
  rw [groupLength, groupData_sum]
  have he : ∀ g ∈ range m,
      (∑ p : Fin 4, siteCopies k p • (fitch (groupSite g p) (balancedGuide m shape)).2) =
        groupMinimum m k + (if shape g = 0 then 0 else k) := by
    intro g hg
    rw [Fin.sum_univ_four]
    by_cases hs : shape g = 0 <;>
      simp [balancedGuide_site_cost m g (mem_range.mp hg), siteCopies, groupMinimum, hs] <;> ring
  rw [sum_congr rfl he, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  simp

theorem balancedGuide_optimal (m k : ℕ) (t : Tree) (ht : leaves t = range (4*m)) :
    groupLength m k (balancedGuide m (fun _ => 0)) ≤ groupLength m k t := by
  simp only [groupLength, groupData_sum]
  apply sum_le_sum
  intro g hg
  apply sum_le_sum
  intro p _
  have h := fitch_site_lower m g t ht (mem_range.mp hg) p
  have eq : (fitch (groupSite g p) (balancedGuide m fun _ => 0)).2 =
      if p = 0 ∧ m = 1 then 0 else 1 := by
    rw [balancedGuide_site_cost m g (mem_range.mp hg)]
    by_cases hp : p = 0 <;> simp [hp]
  rw [eq, nsmul_eq_mul, nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ h

theorem balancedGuide_strict (m k : ℕ) (hk : 0 < k) (shape : ℕ → Shape)
    (hgood : ∃ g < m, shape g = 0) :
    groupLength m k (balancedGuide m shape) < groupLength m k (wrongGuide m) := by
  rw [balancedGuide_length, wrongGuide_length, Nat.add_lt_add_iff_left]
  obtain ⟨g, hg, hg0⟩ := hgood
  calc
    (∑ u ∈ range m, if shape u = 0 then 0 else k) < ∑ _ ∈ range m, k := by
      apply sum_lt_sum
      · intro u _
        split_ifs <;> omega
      · exact ⟨g, mem_range.mpr hg, by simpa [hg0] using hk⟩
    _ = m*k := by simp

end GuideQuartet
