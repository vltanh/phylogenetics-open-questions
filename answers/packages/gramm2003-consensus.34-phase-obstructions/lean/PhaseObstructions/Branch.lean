module
public import PhaseObstructions.Criterion
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

def needed (b : Bool) : Finset (Bool × Bool) :=
  if b then univ.erase (false,false) else univ

theorem needed_size (b : Bool) : (needed b).card = rankBound b := by
  cases b <;> simp [needed,rankBound,card_erase_of_mem,Fintype.card_prod]

theorem small_conflict (rooted : Bool) (A : Matrix R m) (U : Finset R) (P : Phase R m)
    (h : ¬ clean rooted A U P) : ∃ W, conflict rooted A U P W := by
  unfold clean at h
  push Not at h
  obtain ⟨i,j,hij,h⟩ := h
  have own (g : ↥(needed rooted)) :
      ∃ r ∈ U, (wide A r ∨ (A r i).isSome = true ∨ (A r j).isSome = true) ∧
        observed A P r i j g.val := by
    apply (h g.val).resolve_left
    rintro ⟨hr,he⟩
    have hg := g.property
    simp [needed,hr,he] at hg
  choose f hf using own
  refine ⟨(needed rooted).attach.image f,?_,?_,?_⟩
  · intro r hr
    obtain ⟨g,_,rfl⟩ := mem_image.mp hr
    exact (hf g).1
  · exact card_image_le.trans (by rw [card_attach,needed_size])
  · intro hc
    obtain ⟨g,hg⟩ := hc i j hij
    apply hg
    by_cases ha : rooted = true ∧ g = (false,false)
    · exact .inl ha
    have hmem : g ∈ needed rooted := by
      cases rooted <;> simp [needed] at ha ⊢
      exact ha
    let p : ↥(needed rooted) := ⟨g,hmem⟩
    exact .inr ⟨f p,mem_image_of_mem _ (mem_attach _ _),(hf p).2⟩

theorem clean_sub (h : V ⊆ U) (hc : clean rooted A U P) : clean rooted A V P := by
  intro i j hij
  obtain ⟨g,hg⟩ := hc i j hij
  refine ⟨g,?_⟩
  rintro (ha|⟨r,hr,hw,ho⟩)
  · exact hg (.inl ha)
  exact hg (.inr ⟨r,h hr,hw,ho⟩)

variable [DecidableEq R]

theorem search_spec (k : ℕ) :
    search rooted A P k U ↔ ∃ D : Finset R, D.card ≤ k ∧ clean rooted A (U \ D) P := by
  induction k generalizing U with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    by_cases hc : clean rooted A U P
    · exact iff_of_true (.inl hc) ⟨∅,by simp,by simpa⟩
    have hw := small_conflict rooted A U P hc
    rw [or_iff_right hc, dite_eq_left hw]
    obtain ⟨hs,_,hn⟩ := Classical.choose_spec hw
    constructor
    · rintro ⟨r,_,hr⟩
      obtain ⟨D,hd,h⟩ := ih.mp hr
      refine ⟨insert r D,(card_insert_le _ _).trans (Nat.succ_le_succ hd),?_⟩
      apply clean_sub _ h
      intro x hx
      simpa [mem_sdiff,mem_erase,not_or,and_assoc,and_left_comm,and_comm] using hx
    · rintro ⟨D,hd,h⟩
      have no : ¬ Classical.choose hw ⊆ U \ D := fun t => hn (clean_sub t h)
      obtain ⟨r,hr,ht⟩ := not_subset.mp no
      have hrd : r ∈ D := by simpa [hs hr] using ht
      refine ⟨r,hr,ih.mpr ⟨D.erase r,by rw [card_erase_of_mem hrd]; omega,?_⟩⟩
      apply clean_sub _ h
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_erase.mp h1).2,
        fun h3 => h2 (mem_erase.mpr ⟨(mem_erase.mp h1).1,h3⟩)⟩

end PhaseObstructions
