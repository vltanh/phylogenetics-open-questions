module
public import PhaseObstructions.Blocks
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

variable {c : R → R} {a : R} {B : Finset R} {h : ℕ}

theorem copy_obs {s : R} (he : A r = A s) (hq : Q r = P s) {g : Bool × Bool} :
    observed A Q r i j g → observed A P s i j g := by
  simp only [observed,allele,he,hq]
  exact id

theorem block_extension (hs : separated A U c) (hb : bounded A U c h)
    (hl : localFit rooted A U (max 4 (3*h))) (a : R) :
    ∃ Q, blockFit rooted A U (bucket A U c a) Q := by
  let B := bucket A U c a
  have bhu : B ⊆ U := filter_subset _ _
  let T := exterior U B
  have ht (x : Ticket R) (hx : x ∈ T) := (mem_filter.mp (mem_product.mp hx).1).1
  have htest := local_test (rooted := rooted) (A := A) (U := U)
    (fun Z hZ hz => hl Z hZ (hz.trans (le_max_left _ _)))
  obtain ⟨D,hd,hn,rep⟩ := pick B (heterozygous A)
  obtain ⟨V,hv,hdv,⟨P,hp⟩,hc⟩ := gather hl (Subset.trans hd bhu) (hn.trans (hb a))
    ht (fun r hr => outside hs (hd hr))
  have chooseRep (r : R) : ∃ s, r ∈ B → s ∈ D ∧ A r = A s := by
    by_cases hr : r ∈ B
    · obtain ⟨s,hs',he⟩ := rep _ hr
      have nh := (mem_filter.mp hr).2.2
      have nz : (heterozygous A r).Nonempty := card_pos.mp (by omega)
      exact ⟨s,fun _ => ⟨hs',(duplicates htest (bhu hr) (bhu (hd hs')) he nz).symm⟩⟩
    exact ⟨r,fun h => (hr h).elim⟩
  choose f hf using chooseRep
  let Q : Phase R m := fun s => P (f s)
  refine ⟨Q,?_⟩
  intro r hr i j hij hi hj
  have hr' := (hf _ hr).1
  have hrV := hdv hr'
  have ei : A (f r) i = none := by rw [← (hf _ hr).2,hi]
  have ej : A (f r) j = none := by rw [← (hf _ hr).2,hj]
  obtain ⟨S,hS,hSV,hcov⟩ := hc _ hr'
  have allB (g) (s) (hu : s ∈ B) (ho : observed A Q s i j g) : seen rooted A V P i j g :=
    .inr ⟨f s,hdv (hf _ hu).1,copy_obs (hf _ hu).2 rfl ho⟩
  rcases sample_pair hp hrV ei ej hij.ne ht (outside hs (hd hr')) hS hSV hcov with hm|hm
  · obtain ⟨g,hg⟩ := absent hp hij.ne
    refine ⟨g,?_,fun s hu ho => hg (allB g s hu ho)⟩
    rintro (ha|⟨s,hu,ho⟩)
    · exact hg (.inl ha)
    by_cases hh : s ∈ B
    · exact hg (allB g s hh (ho Q))
    obtain ⟨b,rfl⟩ := ho (fun _ _ => false)
    exact hg (hm (s,b) (mem_product.mpr ⟨mem_filter.mpr ⟨hu,hh⟩,mem_univ _⟩))
  obtain ⟨g,hg⟩ := htest i j hij.ne
  exact ⟨g,hg,fun s hu ho => hg (propagate hp hv hrV ei ej hij hm (allB g s hu ho))⟩

theorem combine (hs : separated A U c) (ht : partialTest rooted A U)
    (h : ∀ a, ∃ Q, blockFit rooted A U (bucket A U c a) Q) : fits rooted A U := by
  choose Q hQ using h
  let P : Phase R m := fun r => Q (c r) r
  refine ⟨P,?_⟩
  intro i j hij
  by_cases hn : ∃ r ∈ U, A r i = none ∧ A r j = none
  · obtain ⟨r,hr,hi,hj⟩ := hn
    obtain ⟨g,hg,hg'⟩ := hQ (c r) r
      (mem_filter.mpr ⟨hr,rfl,double hij.ne hi hj⟩) i j hij hi hj
    refine ⟨g,?_⟩
    rintro (ha|⟨s,hu,ho⟩)
    · exact hg (.inl ha)
    by_cases he : A s i ≠ none ∨ A s j ≠ none
    · exact hg (.inr ⟨s,hu,fun _ => static_obs he ho⟩)
    push Not at he
    have eq := hs s hu r hr i j hij.ne he.1 he.2 hi hj
    refine hg' s (mem_filter.mpr ⟨hu,eq,double hij.ne he.1 he.2⟩) ?_
    exact copy_obs rfl (by simp [P,eq]) ho
  obtain ⟨g,hg⟩ := ht i j hij.ne
  refine ⟨g,?_⟩
  rintro (ha|⟨s,hu,ho⟩)
  · exact hg (.inl ha)
  have he : A s i ≠ none ∨ A s j ≠ none := by
    by_contra! he
    exact hn ⟨s,hu,he⟩
  exact hg (.inr ⟨s,hu,fun _ => static_obs he ho⟩)

theorem restriction (h : fits rooted A U) (hs : V ⊆ U) : fits rooted A V := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P,fun i j hij => ?_⟩
  obtain ⟨g,hg⟩ := hp i j hij
  refine ⟨g,?_⟩
  rintro (ha|⟨s,hu,ho⟩)
  · exact hg (.inl ha)
  exact hg (.inr ⟨s,hs hu,ho⟩)

theorem overlap_criterion {R : Type} {m h : ℕ} (rooted : Bool) (A : Matrix R m)
    (U : Finset R) (c : R → R) (hs : separated A U c) (hb : bounded A U c h) :
    fits rooted A U ↔ localFit rooted A U (max 4 (3*h)) := by
  constructor
  · exact fun h _ hv _ => restriction h hv
  intro hl
  exact combine hs (local_test (fun Z hZ hz => hl Z hZ (hz.trans (le_max_left _ _))))
    (block_extension hs hb hl)

end PhaseObstructions
