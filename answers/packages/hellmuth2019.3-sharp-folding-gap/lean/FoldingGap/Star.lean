module

public import FoldingGap.GapDefs
public import FoldingGap.Preimage

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

theorem star_valid (s : 2 ≤ Fintype.card S) : Valid (starNet S) := by
  constructor
  · rintro (_|(_|_)) <;> simp [starNet]
  · rintro (_|(_|_)) <;> simp [starNet]
    exact (nodup_toList _).map (fun _ _ e => Option.some.inj (Option.some.inj e))
  · rintro (_|(_|_)) (_|(_|_)) <;> simp [starNet,Arc]
  · rintro (_|(_|_)) (_|(_|_)) <;> simp [starNet,Arc]
  · rfl
  · rfl
  · rfl
  · simpa [starNet] using s
  · exact fun _ _ e => Option.some.inj (Option.some.inj e)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rintro (_|(_|_)) <;> simp [starNet,s]

theorem star_zero (S : Type) [Fintype S] : hybrids (starNet S) = 0 := by
  rw [hybrids,card_eq_zero]
  ext v
  rw [mem_filter]
  rcases v with _|(_|_) <;> simp [Hybrid,starNet]

def Good.starMap (ok : T.Good) : Placement I (Star S) where
  head i := if h : T.Mixed i then some none else some (some ((ok.single h).choose))
  tail i := if T.Mixed i ∧ ¬ T.spec i then none else some none

theorem Good.star_leaf (ok : T.Good) (h : T.colors i = {a}) :
    ok.starMap.head i = some (some a) := by
  rw [starMap]
  simp only [dite_eq_right (single_pure h)]
  have m := (ok.single (single_pure h)).choose_spec
  rw [singleton_inj.mp (m.symm.trans h)]

theorem Good.star (ok : T.Good) (well : T.well)
    (no : ∀ i, T.spec i → ∀ j ∈ T.branch i, ¬ T.Mixed j) :
    Fits T (starNet S) ok.starMap := by
  have split (i : I) (sp : T.spec i) (X) (m : T.childColor i X) :
      ∃ a, X = {a} ∧ imageOfChild T (starNet S) ok.starMap i (some (some a)) := by
    rcases m with ⟨a,h,rfl⟩|⟨j,e,rfl⟩
    · exact ⟨a,rfl,.inl ⟨a,h,rfl⟩⟩
    obtain ⟨a,h⟩ := ok.single (no i sp j e)
    exact ⟨a,h,.inr ⟨j,e,ok.star_leaf h⟩⟩
  have link (a : S) : Arc (starNet S) (some none) (some (some a)) := by simp [Arc,starNet]
  have live (i : I) (h : T.Mixed i) : ok.starMap.head i = some none := by simp [starMap,h]
  constructor
  · intro i
    split
    · rename_i p
      simp [starMap,p,ok.at_speciation well p]
    · rename_i p
      by_cases m : T.Mixed i
      · simp [starMap,p,m,Arc,starNet]
      · simpa [starMap,m] using link ((ok.single m).choose)
  · intro i sp
    obtain ⟨X,Y,x,y,d⟩ := well i sp
    obtain ⟨a,rfl,p⟩ := split i sp X x
    obtain ⟨b,rfl,q⟩ := split i sp Y y
    rw [live i (ok.at_speciation well sp)]
    exact ⟨_,_,p,q,_,_,link _,link _,fun eq =>
      d (by rw [Option.some.inj (Option.some.inj eq)]),.refl,.refl⟩
  · intro i j e
    by_cases m : T.Mixed j
    · have n : ¬ T.spec i := fun p => no _ p _ e m
      by_cases p : T.spec j
      · exact .inr ⟨by simp [starMap,p,ok.up e m,Relation.ReflTransGen.refl],fun h => (n h).elim⟩
      exact .inl ⟨n,p,by simp [starMap,m,ok.up e m],by simp [starMap,m,ok.up e m,n,p]⟩
    · have d : ¬ T.spec j := fun h => m (ok.at_speciation well h)
      by_cases h : T.Mixed i
      · exact .inr ⟨by simp [starMap,m,h,Relation.ReflTransGen.refl],fun _ r => (d r).elim⟩
      have f : ¬ T.spec i := fun p => h (ok.at_speciation well p)
      obtain ⟨a,r⟩ := ok.single h
      exact .inl ⟨f,d,(ok.star_leaf r).trans (ok.star_leaf (ok.pure_child r e)).symm,
        by simp [starMap,m,h]⟩
  · intro i a p
    by_cases m : T.Mixed i
    · rw [live i m]
      exact ⟨Relation.ReflTransGen.single (link a),fun _ eq => by cases eq⟩
    · obtain ⟨b,r⟩ := ok.single m
      have eq := (ok.support i _).mpr (.inl p)
      rw [r,mem_singleton] at eq
      subst b
      rw [ok.star_leaf r]
      exact ⟨.refl,fun q => (m (ok.at_speciation well q)).elim⟩

theorem Good.force_depth (ok : T.Good) (well : T.well) {m : Mode} (h : Necessary m T) :
    ∃ i, T.spec i ∧ ∃ j ∈ T.branch i, T.Mixed j := by
  by_contra! no
  have cover : Covers T (starNet S) := by
    rintro a b c ⟨d,i,sp,j,e,x,y,_⟩
    exact (no i sp j e (one_lt_card.mpr ⟨a,x,b,y,d.1⟩)).elim
  have p := h _ (starNet S) ⟨.inl (star_valid ok.species),⟨_,ok.star well no⟩,
    fun _ u q => by
      rcases u with _|(_|_) <;> simp [starNet] at q,
    fun _ => cover⟩
  rw [star_zero] at p
  contradiction


end Gene

end FoldingGap
