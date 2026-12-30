module

public import LocusQuartets.Classification

@[expose] public noncomputable section

namespace LocusQuartets.Six

open Filter Topology MeasureTheory
open LocusQuartets.Frame
open scoped Classical

theorem range_pairs : Set.range pairs = ({0,1,2,3} : Set Taxon) := by
  ext x
  simp only [Set.mem_range,Prod.exists,Bool.exists_bool]
  simp [pairs]
  grind

theorem exists_trees : ∃ B T : Tree, TrueTree B ∧ FalseTree T := by
  obtain ⟨B,T,hb,hc,he,ht,hu,hg⟩ := Geometry.exists_six
    (a := (0:Taxon)) (a':=1) (b:=4) (c:=2) (c':=3) (d:=5) (by decide)
  refine ⟨B,T,⟨?_,he⟩,?_,?_⟩
  · rintro (_|_)
    · exact hb
    · exact hc
  · rintro (_|_)
    · exact ht
    · exact hu
  · rw [range_pairs]
    exact hg

theorem distinct_trees {B T : Tree} (hb : TrueTree B) (ht : FalseTree T) : T ≠ B := by
  rintro rfl
  have he := ht.2
  rw [range_pairs] at he
  exact T.compatible hb.2 he (a:=0) (b:=4) (c:=2) (d:=5) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem unique_true {B B' : Tree} (hb : TrueTree B) (hb' : TrueTree B') : B = B' :=
  B.equal_of_six (a:=0) (a':=1) (b:=4) (c:=2) (c':=3) (d:=5) (by decide)
    (hb.1 false) (hb.1 true) (hb'.1 false) (hb'.1 true) hb.2 hb'.2 (.inl rfl)

theorem unique_false {T T' : Tree} (ht : FalseTree T) (ht' : FalseTree T') : T = T' := by
  have he := ht.2
  have he' := ht'.2
  rw [range_pairs] at he he'
  exact T.equal_of_six (a:=0) (a':=1) (b:=4) (c:=2) (c':=3) (d:=5) (by decide)
    (ht.1 false) (ht.1 true) (ht'.1 false) (ht'.1 true) he he' (.inr (.inl rfl))

private theorem group_iff (x : Taxon) : x ∈ Set.range pairs ↔ x < 4 := by
  rw [range_pairs]
  fin_cases x <;> decide

private theorem together_iff (x y : Taxon) :
    pairs.Together x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
  simp [Pairs.Together,pairs,Bool.exists_bool,or_assoc]

private theorem mixed_triple {x y z : Taxon} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    (n₁ : ¬pairs.Together x y) (n₂ : ¬pairs.Together x z) (n₃ : ¬pairs.Together y z)
    (h : x ∈ Set.range pairs ↔ y ∈ Set.range pairs)
    (k : x ∈ Set.range pairs ↔ z ∈ Set.range pairs) : False := by
  simp only [together_iff,group_iff] at *
  revert x y z
  decide +kernel

private theorem forced (q : Profile) (ha : q.x = q.y → q.x = q.z → False)
    (hb : q.x = q.y → q.x = q.w → False) (hc : q.x = q.z → q.x = q.w → False)
    (hd : q.y = q.z → q.y = q.w → False)
    (he : q.x = true → q.w = true → q.y = false → q.z = false → False)
    (hf : q.x = false → q.w = false → q.y = true → q.z = true → False)
    (hg : 0 ≤ q.preference) : q.preference = 1 := by
  obtain ⟨x,y,z,w⟩ := q
  cases x <;> cases y <;> cases z <;> cases w <;> norm_num [Profile.preference] at *

theorem false_preference {T : Tree} (ht : FalseTree T) (f : Frame Taxon)
    (hs : f.Shows T) (hw : ¬pairs.Whole f) : (pairs.profile f).preference = 1 := by
  obtain ⟨h₁,h₂⟩ := ht.1.faces hs
  have hxy : ¬pairs.Together f.x f.y := fun h => hw (.inl h)
  have hzw : ¬pairs.Together f.z f.w := fun h => hw (.inr h)
  have hxz : ¬pairs.Together f.x f.z := fun h => h₁ (.inl h)
  have hyw : ¬pairs.Together f.y f.w := fun h => h₁ (.inr h)
  have hxw : ¬pairs.Together f.x f.w := fun h => h₂ (.inl h)
  have hyz : ¬pairs.Together f.y f.z := fun h => h₂ (.inr h)
  have a := mixed_triple f.xy f.xz f.yz hxy hxz hyz
  have b := mixed_triple f.xy f.xw f.yw hxy hxw hyw
  have c := mixed_triple f.xz f.xw f.zw hxz hxw hzw
  have d := mixed_triple f.yz f.yw f.zw hyz hyw hzw
  have hxw₁ : f.x ∈ Set.range pairs → f.w ∈ Set.range pairs → f.y ∉ Set.range pairs →
      f.z ∉ Set.range pairs → False := fun x w y z => no_other hs ⟨_,ht.2,x,w,y,z⟩
  have hxw₂ : f.x ∉ Set.range pairs → f.w ∉ Set.range pairs → f.y ∈ Set.range pairs →
      f.z ∈ Set.range pairs → False := fun x w y z =>
        no_other hs (Geometry.Topology.Displays.symm ⟨_,ht.2,y,z,x,w⟩)
  apply forced _ _ _ _ _ _ _ (ht.nonneg hs)
  all_goals simp only [Pairs.profile,decide_eq_decide,decide_eq_true_eq,decide_eq_false_iff_not]
  · exact a
  · exact b
  · exact c
  · exact d
  · exact hxw₁
  · exact hxw₂

end LocusQuartets.Six
