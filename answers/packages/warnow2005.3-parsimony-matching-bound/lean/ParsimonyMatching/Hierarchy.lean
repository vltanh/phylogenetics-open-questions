module

public import ParsimonyMatching.Defs

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [DecidableEq X]

def nested (s t : Finset X) : Prop := s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def hierarchy (n : Finset X) (f : Finset (Finset X)) : Prop :=
  (∀ s ∈ f, s ⊆ n ∧ 2 ≤ s.card) ∧ ∀ s ∈ f, ∀ t ∈ f, nested s t

def saturated (n : Finset X) (f : Finset (Finset X)) : Prop :=
  hierarchy n f ∧ ∀ s, s ⊆ n → 2 ≤ s.card → (∀ t ∈ f, nested s t) → s ∈ f

variable {s t n : Finset X} {f : Finset (Finset X)}

omit [DecidableEq X] in
lemma nested.symm (h : nested s t) : nested t s := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

lemma hierarchy_insert (hf : hierarchy n f) (hsub : s ⊆ n) (hc : 2 ≤ s.card)
    (hl : ∀ t ∈ f, nested s t) : hierarchy n (insert s f) := by
  constructor
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hsub,hc⟩
    exact hf.1 t ht
  intro t ht u hu
  rcases mem_insert.mp ht with h₁|h₁ <;> rcases mem_insert.mp hu with h₂|h₂
  · rw [h₁,h₂]; exact Or.inl Subset.rfl
  · rw [h₁]; exact hl _ h₂
  · rw [h₂]; exact (hl _ h₁).symm
  exact hf.2 _ h₁ _ h₂

lemma saturated_extension (hf : hierarchy n f) : ∃ g, f ⊆ g ∧ saturated n g := by
  classical
  let a := n.powerset.powerset.filter (fun g => f ⊆ g ∧ hierarchy n g)
  have mem (g) (hs : f ⊆ g) (hg : hierarchy n g) : g ∈ a :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun s hs => mem_powerset.mpr (hg.1 s hs).1),hs,hg⟩
  obtain ⟨g,hg,hmax⟩ := exists_max_image a card ⟨f,mem f Subset.rfl hf⟩
  obtain ⟨hsub,hg'⟩ := (mem_filter.mp hg).2
  refine ⟨g,hsub,hg',?_⟩
  intro s hs hc h
  have hi := hmax (insert s g) (mem _ (hsub.trans (subset_insert ..))
    (hierarchy_insert hg' hs hc h))
  by_contra he
  rw [card_insert_of_notMem he] at hi
  omega

lemma saturated_sub (hf : saturated n f) (hn : s ⊆ n)
    (hproper : ∀ u ∈ f.erase n, u ⊆ s ∨ Disjoint u s) :
    saturated s (f.filter (· ⊆ s)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u hu
    exact ⟨(mem_filter.mp hu).2,(hf.1.1 _ (mem_filter.mp hu).1).2⟩
  · intro u hu v hv
    exact hf.1.2 _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
  intro u hu hc h
  refine mem_filter.mpr ⟨hf.2 _ (hu.trans hn) hc ?_,hu⟩
  intro v hv
  by_cases hve : v = n
  · exact Or.inl (hve ▸ hu.trans hn)
  rcases hproper _ (mem_erase.mpr ⟨hve,hv⟩) with hvs|hvs
  · exact h _ (mem_filter.mpr ⟨hv,hvs⟩)
  exact Or.inr (Or.inr (hvs.symm.mono_left hu))

lemma proper_branch (hf : saturated n f) (hn : 3 ≤ n.card) :
    ∃ s ∈ f.erase n, ∀ u ∈ f.erase n, u ⊆ s ∨ Disjoint u s := by
  have hne : (f.erase n).Nonempty := by
    by_contra h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < n.card by omega)
    have hs : ({x,y} : Finset X) ⊆ n := by simp [insert_subset_iff,hx,hy]
    have hc : ({x,y} : Finset X).card = 2 := card_pair hxy
    have hl : ({x,y} : Finset X) ∈ f := by
      refine hf.2 _ hs hc.ge ?_
      intro u hu
      have he : u = n := by
        by_contra hn
        exact h ⟨_,mem_erase.mpr ⟨hn,hu⟩⟩
      exact Or.inl (he ▸ hs)
    exact h ⟨_,mem_erase.mpr ⟨fun he => by rw [he] at hc; omega,hl⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image _ card hne
  refine ⟨s,hs,?_⟩
  intro u hu
  rcases hf.1.2 _ (mem_erase.mp hu).2 _ (mem_erase.mp hs).2 with h|h|h
  · exact Or.inl h
  · exact Or.inl (eq_of_subset_of_card_le h (hmax u hu)).ge
  exact Or.inr h

lemma saturated_card (hf : saturated n f) : f.card = n.card - 1 := by
  induction n using Finset.strongInductionOn generalizing f with
  | _ n ih =>
    by_cases hn : n.card < 2
    · have he : f = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
        have hs := hf.1.1 u hu
        exact hn.not_ge (hs.2.trans (card_le_card hs.1))
      rw [he,card_empty]; omega
    have hroot : n ∈ f := hf.2 _ Subset.rfl (by omega) fun u hu =>
      Or.inr (Or.inl (hf.1.1 _ hu).1)
    by_cases hx : n.card = 2
    · have he : f = {n} := by
        ext u
        rw [mem_singleton]
        exact ⟨fun hu => eq_of_subset_of_card_le (hf.1.1 u hu).1
          (hx.symm ▸ (hf.1.1 u hu).2),fun h => h.symm ▸ hroot⟩
      rw [he,card_singleton]; omega
    obtain ⟨s,hs,hpart⟩ := proper_branch hf (by omega)
    obtain ⟨hsn,hsf⟩ := mem_erase.mp hs
    obtain ⟨hs,hc⟩ := hf.1.1 _ hsf
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hsn⟩)
    have hb : n \ s ⊆ n := sdiff_subset
    have hbcard := card_sdiff_of_subset hs
    have hbpart (u) (hu : u ∈ f.erase n) : u ⊆ n \ s ∨ Disjoint u (n \ s) := by
      rcases hpart _ hu with h|h
      · exact Or.inr (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (h hi))
      exact Or.inl (subset_sdiff.mpr ⟨(hf.1.1 _ (mem_erase.mp hu).2).1,h⟩)
    have ha := ih s (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hsn⟩)
      (saturated_sub hf hs hpart)
    have hbc := ih (n \ s) (Finset.ssubset_iff_subset_ne.mpr ⟨hb,by
      intro h; have hh := congrArg card h; omega⟩) (saturated_sub hf hb hbpart)
    have he (v : Finset X) (hne : ¬ n ⊆ v) :
        (f.erase n).filter (· ⊆ v) = f.filter (· ⊆ v) := by
      ext u; simp only [mem_filter,mem_erase]; grind
    have hnsa : ¬ n ⊆ s := fun h => hlt.not_ge (card_le_card h)
    have hnsb : ¬ n ⊆ n \ s := fun h => by have h' := card_le_card h; omega
    have hcomp : (f.erase n).filter (fun u => ¬ u ⊆ s) = (f.erase n).filter (· ⊆ n \ s) := by
      ext u; simp only [mem_filter,and_congr_right_iff]
      intro hu
      constructor
      · intro h
        exact subset_sdiff.mpr ⟨(hf.1.1 _ (mem_erase.mp hu).2).1,(hpart _ hu).resolve_left h⟩
      intro hb hs
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by
        have := (hf.1.1 _ (mem_erase.mp hu).2).2
        omega)
      exact (mem_sdiff.mp (hb hx)).2 (hs hx)
    have hh := card_filter_add_card_filter_not (s := f.erase n) (· ⊆ s)
    rw [hcomp,he s hnsa,he _ hnsb,ha,hbc,card_erase_of_mem hroot] at hh
    omega

end ParsimonyMatchingProof
