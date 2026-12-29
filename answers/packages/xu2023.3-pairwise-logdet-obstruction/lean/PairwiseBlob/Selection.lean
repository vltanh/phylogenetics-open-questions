module

public import PairwiseBlob.Clock

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

variable {D : Distances α} {ε : ℝ} {C : V → Prop}

theorem Cut.sides [Fintype V] (hc : Cut N Y A B C u v) :
    ∃ P Q, Joined N P v ∧ Joined N Q N.root ∧ Disjoint P Q ∧
      (∀ a ∈ A, N.taxon a ∈ P) ∧ ∀ b ∈ B, N.taxon b ∈ Q := by
  classical
  let P := univ.filter fun z => N.Active Y z ∧ C z
  let Q := univ.filter fun z => N.Active Y z ∧ ¬C z
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hn
    obtain ⟨hact, hcol⟩ := (mem_filter.mp hx).2
    have hr : x ≠ N.root := fun he => hc.root (he ▸ hcol)
    obtain ⟨y, e⟩ := N.incoming x hr
    have hy : C y := by
      by_contra h
      exact hn (hc.only _ _ e hact (fun eq => h (eq.mpr hcol))).2
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hact.mono (.single e), hy⟩, e⟩
  · intro x hx hn
    obtain ⟨hact, hcol⟩ := (mem_filter.mp hx).2
    obtain ⟨y, e⟩ := N.incoming x hn
    have hy : ¬C y := fun h => hcol (hc.forward h (.single _ e) hact)
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hact.mono (.single e), hy⟩, e⟩
  · exact disjoint_left.mpr fun _ hp hq => (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.2
  · exact fun _ ha => mem_filter.mpr
      ⟨mem_univ _, ⟨_, (hc.yes _ ha).1, .refl _ _⟩, (hc.yes _ ha).2⟩
  exact fun _ hb => mem_filter.mpr
    ⟨mem_univ _, ⟨_, (hc.no _ hb).1, .refl _ _⟩, (hc.no _ hb).2⟩

variable [DecidableEq α]

omit [DecidableEq V] in
theorem candidate_eq (hs : A ⊆ Y) (ha : a ∈ A) {R : α → α → Prop}
    (h : ∀ i ∈ A, i ≠ a → ∀ j ∈ Y \ A, R i j ∧ ¬R j i) :
    candidate Y a (Y \ A).card R = A := by
  classical
  ext i
  constructor
  · intro hm
    rcases mem_insert.mp hm with rfl | hm
    · exact ha
    obtain ⟨hi, hk⟩ := mem_filter.mp hm
    by_contra hn
    have ho := mem_sdiff.mpr ⟨(mem_erase.mp hi).2, hn⟩
    refine not_lt_of_ge hk (card_lt_card ⟨?_, ?_⟩)
    · intro j hj
      obtain ⟨hj', _, hr⟩ := mem_filter.mp hj
      refine mem_sdiff.mpr ⟨(mem_erase.mp hj').2, fun hm => ?_⟩
      exact (h j hm (mem_erase.mp hj').1 i ho).2 hr
    exact fun sub => (mem_filter.mp (sub ho)).2.1 rfl
  intro hi
  by_cases hm : i = a
  · subst i; exact mem_insert_self _ _
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hm, hs hi⟩, card_le_card ?_⟩)
  intro j hj
  obtain ⟨hy, hn⟩ := mem_sdiff.mp hj
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hn (he.symm ▸ ha), hy⟩,
    fun he => hn (he.symm ▸ hi), (h i hi hm j hj).1⟩

variable [Fintype V]

theorem Model.Split.candidate (s : N.Split Y A) (ha : a ∈ A) (hb : b ∈ Y \ A)
    (g : Gap N l (8*ε)) (hd : Close D (N.data l) ε) (he : Close (N.data l) D ε) :
    candidate (Y.erase b) a (Y.erase b \ A).card
      (fun i j => PairTest D (4*ε) a i j b) = A := by
  have hs : A ⊆ Y.erase b := fun _ hi => mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp hb).2 (eq ▸ hi), s.sub hi⟩
  apply candidate_eq hs ha
  intro i hi hin j hj
  obtain ⟨hy, hn⟩ := mem_sdiff.mp hj
  have ho := mem_sdiff.mpr ⟨(mem_erase.mp hy).2, hn⟩
  refine ⟨(split_iff_noisy s.sub s.pos s.neg g hd he).mp s _ ha _ hi _ ho _ hb, ?_⟩
  intro ht
  have hh := ht.transport hd he
  rw [show 4 * ε + 4 * ε = 8 * ε by linarith] at hh
  have hb' := (mem_erase.mp hy).1.symm
  rcases s.oriented with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
  · obtain ⟨P, Q, jp, jq, hpq, h₁, h₂⟩ := hc.sides
    exact disjoint_reject g hin.symm hb' (h₁ _ ha) (h₁ _ hi) (h₂ _ ho) (h₂ _ hb)
      jp jq hpq hh
  obtain ⟨P, Q, jp, jq, hpq, h₁, h₂⟩ := hc.sides
  exact disjoint_reject g hin.symm hb' (h₂ _ ha) (h₂ _ hi) (h₁ _ ho) (h₁ _ hb)
    jq jp hpq.symm hh

omit [DecidableEq α] in
theorem Model.present (N : Model α V) (l : Lengths V) (a b : α) :
    (N.data l a b).Nonempty := by
  have j : Joined N univ N.root := by
    intro z _ hn
    obtain ⟨_, h⟩ := N.incoming _ hn
    exact ⟨_, mem_univ _, h⟩
  obtain ⟨_, p, _⟩ := j.trek (mem_univ (N.taxon a)) (mem_univ (N.taxon b))
  exact ⟨_, _, p, rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem Lower.candidate (hw : Lower D A (Y \ A) ε) (he : 0 ≤ ε)
    (hs : A ⊆ Y) (ha : a ∈ A) (hne : ∀ i j, (D i j).Nonempty) :
    candidate Y a (Y \ A).card (fun i j => ∀ x ∈ D a i, ∀ y ∈ D a j, x < y) = A := by
  refine candidate_eq hs ha (fun i hi hn j hj => ?_)
  have hlt : ∀ x ∈ D a i, ∀ y ∈ D a j, x < y := by
    intro x hx y hy
    exact lt_of_le_of_lt (le_add_of_nonneg_right he)
      (hw _ ha _ hi hn.symm _ ha _ hj _ hx _ hy)
  obtain ⟨x, hx⟩ := hne a i
  obtain ⟨y, hy⟩ := hne a j
  exact ⟨hlt, fun h => (hlt _ hx _ hy).not_ge (h y hy x hx).le⟩

end PairwiseBlob.Network
