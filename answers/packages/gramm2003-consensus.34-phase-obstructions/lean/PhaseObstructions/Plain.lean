module
public import PhaseObstructions.Parity
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

theorem solve_equations (rooted : Bool) (A : Matrix R m) (U : Finset R) :
    fits rooted A U ↔ equations rooted A U := by
  constructor
  · rintro ⟨P,hp⟩
    unfold fitsPhase at hp
    choose! g hg using hp
    refine ⟨P,fun i j => !((g i j).1 ^^ (g i j).2),fun i j hij => ⟨⟨g i j,?_,?_⟩,?_⟩⟩
    · rintro (ha|⟨r,hr,h⟩)
      · exact hg i j hij (.inl ha)
      exact hg i j hij (.inr ⟨r,hr,h P⟩)
    · simp
    · intro r hr hi hj
      exact bool_unique (fun e => hg i j hij (.inr ⟨r,hr,(diag_obs hi hj).mpr e⟩)) (by simp)
  · rintro ⟨P,d,h⟩
    refine ⟨P,fun i j hij => ?_⟩
    obtain ⟨⟨g,hg,hd⟩,hp⟩ := h i j hij
    refine ⟨g,?_⟩
    rintro (ha|⟨r,hr,ho⟩)
    · exact hg (.inl ha)
    by_cases hn : A r i ≠ none ∨ A r j ≠ none
    · exact hg (.inr ⟨r,hr,fun _ => static_obs hn ho⟩)
    push Not at hn
    exact hd (((diag_obs hn.1 hn.2).mp ho).symm.trans (hp r hr hn.1 hn.2))

theorem seen_swap {g : Bool × Bool} (h : seen rooted A U P i j g) :
    seen rooted A U P j i g.swap := by
  rcases h with ⟨hr,rfl⟩|⟨r,hr,b,rfl⟩
  · exact .inl ⟨hr,rfl⟩
  exact .inr ⟨r,hr,b,rfl⟩

theorem absent (hf : fitsPhase rooted A U P) (ne : i ≠ j) :
    ∃ g, ¬seen rooted A U P i j g := by
  rcases ne.lt_or_gt with h|h
  · exact hf i j h
  obtain ⟨g,hg⟩ := hf j i h
  exact ⟨g.swap,fun a => hg (seen_swap a)⟩

theorem local_test (hl : localFit rooted A U 4) : partialTest rooted A U := by
  intro i j hij
  by_cases hu : U.Nonempty
  · obtain ⟨a,ha⟩ := hu
    by_contra! bad
    have fn (g : Bool × Bool) : ∃ r ∈ U, ∀ V : Finset R, r ∈ V →
        ∀ P, seen rooted A V P i j g := by
      rcases bad g with h|⟨r,hr,ho⟩
      · exact ⟨a,ha,fun _ _ _ => .inl h⟩
      exact ⟨r,hr,fun _ h P => .inr ⟨r,h,ho P⟩⟩
    choose f h using fn
    have hs : univ.image f ⊆ U := by
      intro x hx
      obtain ⟨g,_,rfl⟩ := mem_image.mp hx
      exact (h g).1
    obtain ⟨P,hp⟩ := hl _ hs (card_image_le.trans (by simp [Fintype.card_prod]))
    obtain ⟨g,hg⟩ := absent hp hij
    exact hg ((h g).2 _ (mem_image_of_mem _ (mem_univ _)) P)
  · exact ⟨(true,true),by simp [inevitable,not_nonempty_iff_eq_empty.mp hu]⟩

theorem one_sided (hi : A r i = none) {y : Bool} (hj : A r j = some y) (x : Bool) :
    observed A P r i j (x,y) := by
  use (P r i ^^ x)
  simp only [allele,hi,hj]
  cases P r i <;> cases x <;> rfl

theorem duplicates {s : R} (ht : partialTest rooted A U) (hr : r ∈ U) (hs : s ∈ U)
    (he : heterozygous A s = heterozygous A r) (hn : (heterozygous A r).Nonempty) :
    A s = A r := by
  obtain ⟨x,hx⟩ := hn
  have h (i) : A s i = none ↔ A r i = none := by rw [← mem_het,← mem_het,he]
  have xr := mem_het.mp hx
  have xs := (h x).mpr xr
  funext j
  by_cases hj : A r j = none
  · exact ((h j).mpr hj).trans hj.symm
  have ne : x ≠ j := fun e => hj (e ▸ xr)
  obtain ⟨g,hg⟩ := ht x j ne
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hj
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (mt (h j).mp hj)
  have ha' : a ≠ g.2 := by
    intro e
    subst a
    exact hg (.inr ⟨r,hr,fun _ => one_sided xr ha _⟩)
  have hb' : b ≠ g.2 := by
    intro e
    subst b
    exact hg (.inr ⟨s,hs,fun _ => one_sided xs hb _⟩)
  rw [ha,hb,bool_unique ha' hb']

end PhaseObstructions
