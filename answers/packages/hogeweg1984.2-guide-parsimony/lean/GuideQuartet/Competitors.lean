module
public import GuideQuartet.GroupCosts

public noncomputable section
namespace GuideQuartet
open Finset

private def nearPair (g : ℕ) (h : Shape) : Finset ℕ :=
  {4*g, 4*g + (h.val+1)}

private def farPair (g : ℕ) (h : Shape) : Finset ℕ :=
  if h = 0 then {4*g+2,4*g+3}
  else if h = 1 then {4*g+1,4*g+3}
  else {4*g+1,4*g+2}

private theorem nearPair_card (g : ℕ) (h : Shape) : (nearPair g h).card = 2 := by
  rw [nearPair, card_insert_of_notMem]
  · simp
  · simp

private theorem farPair_card (g : ℕ) (h : Shape) : (farPair g h).card = 2 := by
  fin_cases h <;> simp [farPair, card_insert_of_notMem]

private theorem nearPair_subset (g : ℕ) (h : Shape) : nearPair g h ⊆ groupBlock g := by
  fin_cases h <;> simp [nearPair, groupBlock, insert_subset_iff]

private theorem farPair_subset (g : ℕ) (h : Shape) : farPair g h ⊆ groupBlock g := by
  fin_cases h <;> simp [farPair, groupBlock, insert_subset_iff]

private theorem zero_not_far (g : ℕ) (h : Shape) : 0 ∉ farPair g h := by
  fin_cases h <;> simp [farPair]

private theorem farPair_injective (g : ℕ) : Function.Injective (farPair g) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    have h₁ := congrArg (fun S : Finset ℕ => 4*g+1 ∈ S) h
    have h₂ := congrArg (fun S : Finset ℕ => 4*g+2 ∈ S) h
    simp [farPair] at h₁ h₂

private theorem head_not_tail (g : ℕ) (h h' : Shape) : nearPair g h ≠ farPair g h' := by
  intro he
  have hm : 4*g ∈ farPair g h' := he ▸ (by simp [nearPair])
  fin_cases h' <;> simp [farPair] at hm

private theorem clades_balanced (g : ℕ) (h : Shape) :
    clades (balancedGroup g h) = {groupBlock g, nearPair g h, farPair g h} := by
  fin_cases h <;> ext A <;>
    simp [balancedGroup, clades, leaves, groupLeaf, groupBlock, nearPair, farPair,
      or_assoc, or_comm, or_left_comm, insert_comm]
  have h : ({4*g, 4*g+1, 4*g+3, 4*g+2} : Finset ℕ) = {4*g, 4*g+1, 4*g+2, 4*g+3} := by
    ext i
    simp [or_comm, or_left_comm]
  rw [h]
  tauto

private theorem clades_group_subset (m g : ℕ) (shape : ℕ → Shape) (hg : g < m) :
    clades (balancedGroup g (shape g)) ⊆ clades (balancedGuide m shape) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have he : g = 0 := by omega
      subst g
      exact Subset.rfl
    | succ m =>
      change _ ⊆ clades (.join (balancedGuide (m+1) shape) (balancedGroup (m+1) (shape (m+1))))
      intro S hS
      by_cases he : g = m+1
      · subst g
        simp [clades, hS]
      · simp [clades, ih (by omega) hS]

private theorem clades_group_classification (m : ℕ) (shape : ℕ → Shape)
    (S : Finset ℕ) (hS : S ∈ clades (balancedGuide m shape)) :
    4 ∣ S.card ∨ ∃ g < m, S = nearPair g (shape g) ∨ S = farPair g (shape g) := by
  induction m with
  | zero => simp [balancedGuide, combineGroups, clades] at hS
  | succ m ih =>
    cases m with
    | zero =>
      change S ∈ clades (balancedGroup 0 (shape 0)) at hS
      rw [clades_balanced] at hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | h
      · simp [groupBlock_card]
      · exact Or.inr ⟨0, by decide, h⟩
    | succ m =>
      let front := balancedGuide (m+1) shape
      let last := balancedGroup (m+1) (shape (m+1))
      change S ∈ clades (.join front last) at hS
      simp only [clades, mem_insert, mem_union] at hS
      rcases hS with rfl | hs | hs
      · have he : leaves front ∪ leaves last = range (4*(m+2)) := by
          change leaves (balancedGuide (m+2) shape) = _
          exact leaves_combineGroups _ (fun u => leaves_balancedGroup u _) _ (by omega)
        rw [he, card_range]
        exact Or.inl ⟨_, rfl⟩
      · rcases ih hs with h | ⟨g, hg, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g, by omega, h⟩
      · change S ∈ clades (balancedGroup (m+1) (shape (m+1))) at hs
        rw [clades_balanced] at hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | h
        · simp [groupBlock_card]
        · exact Or.inr ⟨m+1, by omega, h⟩

private theorem clades_subset_leaves (t : Tree) {S : Finset ℕ} (hS : S ∈ clades t) :
    S ⊆ leaves t := by
  induction t with
  | leaf i => simp [clades] at hS
  | join a b ha hb =>
    simp only [clades, mem_insert, mem_union] at hS
    rcases hS with rfl | hs | hs
    · exact Subset.rfl
    · exact (ha hs).trans subset_union_left
    · exact (hb hs).trans subset_union_right

private theorem farPair_mem_key (m g : ℕ) (shape : ℕ → Shape) (hg : g < m) :
    farPair g (shape g) ∈ key (balancedGuide m shape) := by
  have hclade : farPair g (shape g) ∈ clades (balancedGuide m shape) := by
    apply clades_group_subset m g shape hg
    rw [clades_balanced]
    simp
  have hles : leaves (balancedGuide m shape) = range (4*m) :=
    leaves_combineGroups _ (fun u => leaves_balancedGroup u _) _ (by omega)
  have hsub := clades_subset_leaves _ hclade
  rw [key, mem_filter]
  refine ⟨mem_image.mpr ⟨_, hclade, by simp [zero_not_far]⟩, ?_, ?_⟩
  · simp [farPair_card]
  · rw [card_sdiff_of_subset hsub, hles, card_range, farPair_card]
    omega

private theorem groupPair_same_block {g u : ℕ} {S : Finset ℕ}
    (hn : S.Nonempty) (hg : S ⊆ groupBlock g) (hu : S ⊆ groupBlock u) : g = u := by
  obtain ⟨i, hi⟩ := hn
  exact (mem_groupBlock.mp (hg hi)).symm.trans (mem_groupBlock.mp (hu hi))

private theorem complement_cherries (h : Shape) :
    range 4 \ nearPair 0 h = farPair 0 h ∧ range 4 \ farPair 0 h = nearPair 0 h := by
  fin_cases h <;> decide

private theorem farPair_recovers (m g : ℕ) (shape : ℕ → Shape) (h : Shape) (hg : g < m)
    (hk : farPair g h ∈ key (balancedGuide m shape)) : h = shape g := by
  have hsize := farPair_card g h
  have hne : (farPair g h).Nonempty := card_pos.mp (by omega)
  have hles : leaves (balancedGuide m shape) = range (4*m) :=
    leaves_combineGroups _ (fun u => leaves_balancedGroup u _) m (by omega)
  obtain ⟨S, hS, he⟩ := mem_image.mp (mem_filter.mp hk).1
  have hcl := clades_group_classification m shape S hS
  by_cases hzero : 0 ∈ S
  · simp only [if_pos hzero] at he
    have hcard := congrArg Finset.card he
    rw [card_sdiff_of_subset (clades_subset_leaves _ hS), hles, card_range, hsize] at hcard
    rcases hcl with ⟨a, ha⟩ | ⟨u, hu, hcl⟩
    · have hsub := card_le_card (clades_subset_leaves _ hS)
      rw [hles, card_range] at hsub
      omega
    · have hc : S.card = 2 := by rcases hcl with rfl | rfl <;> simp [nearPair_card, farPair_card]
      have hm : m = 1 := by omega
      have hg0 : g = 0 := by omega
      have hu0 : u = 0 := by omega
      subst g
      subst u
      subst m
      rcases hcl with rfl | rfl
      · rw [hles, (complement_cherries (shape 0)).1] at he
        exact (farPair_injective 0 he).symm
      · exact (zero_not_far _ _ hzero).elim
  · simp only [if_neg hzero] at he
    rcases hcl with ⟨a, ha⟩ | ⟨u, _, hcl⟩
    · rw [he, hsize] at ha
      omega
    · rcases hcl with rfl | rfl
      · have hgu := groupPair_same_block hne (farPair_subset g h)
          (by rw [← he]; exact nearPair_subset u (shape u))
        subst u
        exact (head_not_tail _ _ _ he).elim
      · have hgu := groupPair_same_block hne (farPair_subset g h)
          (by rw [← he]; exact farPair_subset u (shape u))
        subst u
        exact (farPair_injective g he).symm

private def shapeOutside {m : ℕ} (f : Fin m → Shape) (g : ℕ) : Shape :=
  if h : g < m then f ⟨g,h⟩ else 0

private theorem key_group_injective (m : ℕ) :
    Function.Injective (fun f : Fin m → Shape => key (balancedGuide m (shapeOutside f))) := by
  intro a b he
  change key (balancedGuide m (shapeOutside a)) = key (balancedGuide m (shapeOutside b)) at he
  funext g
  have hm := farPair_mem_key m g.val (shapeOutside a) g.isLt
  rw [he] at hm
  have hr := farPair_recovers m g.val (shapeOutside b) _ g.isLt hm
  simpa [shapeOutside, g.isLt] using hr

theorem competing_guides (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ competitors : Finset Tree,
      competitors.card = 3^m - 2^m ∧ Set.InjOn key (competitors : Set Tree) ∧
      ∀ t ∈ competitors, wellFormed t ∧ leaves t = range (4*m) ∧
        groupLength m k t < groupLength m k (wrongGuide m) := by
  classical
  let tree (f : Fin m → Shape) := balancedGuide m (shapeOutside f)
  let badMap (f : Fin m → Fin 2) : Fin m → Shape := fun g => (f g).succ
  let bad := univ.image badMap
  let good := (univ : Finset (Fin m → Shape)) \ bad
  have bad_inj : Function.Injective badMap := by
    intro a b he
    funext i
    have hh := congrFun he i
    apply Fin.ext
    have hv := congrArg Fin.val hh
    simpa [badMap] using hv
  have bad_iff (f : Fin m → Shape) : f ∈ bad ↔ ∀ g, f g ≠ 0 := by
    constructor
    · intro hf
      obtain ⟨x, _, rfl⟩ := mem_image.mp hf
      intro g
      exact Fin.succ_ne_zero _
    · intro hf
      let p (g : Fin m) : Fin 2 := ⟨(f g).val - 1, by have := (f g).isLt; omega⟩
      refine mem_image.mpr ⟨p, mem_univ _, ?_⟩
      funext g
      apply Fin.ext
      have hn : (f g).val ≠ 0 := fun he => hf g (Fin.ext he)
      change (f g).val - 1 + 1 = (f g).val
      omega
  have tree_inj : Function.Injective tree := by
    intro a b he
    exact key_group_injective m (congrArg key he)
  refine ⟨good.image tree, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ tree_inj, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ bad_inj]
    simp
  · intro s hs t ht he
    obtain ⟨a, _, rfl⟩ := mem_image.mp hs
    obtain ⟨b, _, rfl⟩ := mem_image.mp ht
    exact congrArg tree (key_group_injective m he)
  · intro t ht
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ht
    have hgood : ∃ g, f g = 0 := by
      by_contra! hv
      exact (mem_sdiff.mp hf).2 ((bad_iff f).mpr hv)
    refine ⟨wellFormed_combineGroups _ (fun g => leaves_balancedGroup g _) (fun g => wellFormed_balancedGroup g _) m,
      leaves_combineGroups _ (fun g => leaves_balancedGroup g _) m hm, ?_⟩
    obtain ⟨g, hg⟩ := hgood
    exact balancedGuide_strict _ _ hk _ ⟨g.val, g.isLt, by simp [shapeOutside, g.isLt, hg]⟩

end GuideQuartet
