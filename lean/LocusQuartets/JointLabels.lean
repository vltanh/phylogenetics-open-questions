module

public import LocusQuartets.Conjecture

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Six
open Root (Split)

local instance : LawfulBEq Split where
  eq_of_beq := by rintro (_|_|_) (_|_|_) <;> decide
  rfl := by rintro (_|_|_) <;> decide
open scoped Classical

/-- The transversal coordinates stand for the true, grouped, and other
mixed splits, in that order. For a complete cherry the true pair is
first and the alternatives are ordered by their partner of a fixed tip. -/
abbrev Key := Option Bool × Split

def summarize (m : Taxon → Bool) (together : Taxon → Taxon → Bool) : Key :=
  let first := m 0 && m 1
  let second := m 2 && m 3
  let next (i : Taxon) := if first then together 0 i else together 2 i
  let pick : Taxon := if !first && m 0 then 0 else if !first && m 1 then 1 else
    if first && m 2 then 2 else if first && m 3 then 3 else 4
  if first || second then
    (some (first && second), if together 0 1 || together 2 3 then .xy else
      if next pick then .xz else .xw)
  else
    (none, if together 0 4 || together 1 4 then .xy else
      if together 4 5 then .xz else .xw)

def code (a c : Taxon → Bool) :=
  summarize (fun i => a i || c i)
    (fun i j => (a i && a j) || (c i && c j))

def key (A C : Set Taxon) := code (fun i => decide (i ∈ A)) (fun i => decide (i ∈ C))

def idx (x y z w : Taxon) :=
  code (fun i => i == x || i == y) (fun i => i == z || i == w)

theorem key_idx (x y z w : Taxon) : key {x,y} {z,w} = idx x y z w := by
  unfold key idx
  congr 1 <;> funext i <;> apply Bool.eq_iff_iff.mpr <;> simp

def matched (x y : Taxon) :=
  ((x == 0 && y == 1) || (x == 1 && y == 0) ||
    (x == 2 && y == 3) || (x == 3 && y == 2))

def pairOn (x y z w : Taxon) := matched x y || matched z w

def groupIn (x : Taxon) := (x == 0 || x == 1 || x == 4)

def balanced (x y z w : Taxon) :=
  (groupIn x && groupIn y && !groupIn z && !groupIn w) ||
  (groupIn z && groupIn w && !groupIn x && !groupIn y)

def flagged (x : Taxon) := (x == 0 || x == 1 || x == 2 || x == 3)

def fits (q : Profile) (i j : Split) :=
  i != j && (q.x.toNat + q.y.toNat + q.z.toNat + q.w.toNat == 2) &&
    ((q.x == q.y) == (i == .xz)) && ((q.x == q.z) == (j == .xz))

def accepted (x y z w : Taxon) :=
  !(pairOn x z y w || pairOn x w y z) && x != y && z != w &&
    x != z && x != w && y != z && y != w

def law (x y z w : Taxon) :=
  let i := idx x y z w
  let j := idx x z y w
  if pairOn x y z w then
    let a := some (matched x y && matched z w)
    i == (a,.xy) && j.1 == a && j.2 != .xy
  else
    i.1.isNone && j.1.isNone &&
    fits ⟨flagged x,flagged y,flagged z,flagged w⟩ i.2 j.2 &&
    (balanced x y z w == (i.2 == .xy)) &&
    (balanced x z y w == (j.2 == .xy)) &&
    (balanced x y z w || balanced x z y w || balanced x w y z)

set_option maxHeartbeats 3000000 in
private theorem checked : ∀ x y z w : Taxon,
    accepted x y z w = true → law x y z w = true := by decide +kernel

theorem matched_eq (x y : Taxon) : matched x y = true ↔ pairs.Together x y := by
  simp [matched,Pairs.Together,Six.pairs,Bool.exists_bool,or_assoc]

theorem pairOn_eq (f : Frame Taxon) : pairOn f.x f.y f.z f.w = true ↔ pairs.Whole f := by
  simp only [pairOn,Bool.or_eq_true,matched_eq,Pairs.Whole]

theorem flagged_eq (x : Taxon) : flagged x = decide (x ∈ Set.range pairs) := by
  apply Bool.eq_iff_iff.mpr
  simp [flagged,range_pairs,or_assoc]

theorem valid (f : Frame Taxon) (h : pairs.Faces f) : law f.x f.y f.z f.w = true := by
  apply checked
  have h₁ := (pairOn_eq (Frame.cross f)).not.mpr h.1
  have h₂ := (pairOn_eq (Frame.cross (Frame.flip f))).not.mpr h.2
  change pairOn f.x f.z f.y f.w ≠ true at h₁
  change pairOn f.x f.w f.y f.z ≠ true at h₂
  simp [accepted,h₁,h₂,f.xy,f.zw,f.xz,f.xw,f.yz,f.yw]

theorem shows {B : Tree} (hb : TrueTree B) (f : Frame Taxon)
    (h : balanced f.x f.y f.z f.w = true) : f.Shows B := by
  have hg (x : Taxon) : groupIn x = true ↔ x ∈ ({0,1,4} : Set Taxon) := by simp [groupIn,or_assoc]
  simp only [balanced,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,hg,Ne] at h
  rcases h with ⟨⟨⟨hx,hy⟩,hz⟩,hw⟩|⟨⟨⟨hz,hw⟩,hx⟩,hy⟩
  · exact ⟨_,hb.2,hx,hy,hz,hw⟩
  · exact Geometry.Topology.Displays.symm ⟨_,hb.2,hz,hw,hx,hy⟩

def position (i j : Split) := if i = .xy then Split.xy else if j = .xy then .xz else .xw

theorem whole {f : Frame Taxon} (hf : pairs.Faces f) (hw : pairs.Whole f) :
    key {f.x,f.y} {f.z,f.w} = (some (pairs.two f),.xy) ∧
    ∃ j, j ≠ Split.xy ∧ key {f.x,f.z} {f.y,f.w} = (some (pairs.two f),j) := by
  have h := valid f hf
  simp only [law,(pairOn_eq f).mpr hw,ite_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  have he : (matched f.x f.y && matched f.z f.w) = pairs.two f := by
    simp [Pairs.two,← matched_eq]
  rw [he] at h
  rw [key_idx,key_idx]
  exact ⟨h.1.1,_,h.2,Prod.ext h.1.2 rfl⟩

theorem transversal {B : Tree} (hb : TrueTree B)
    {f : Frame Taxon} (hf : pairs.Faces f) (hw : ¬pairs.Whole f) :
    ∃ i j, fits (pairs.profile f) i j = true ∧ f.split B = position i j ∧
      key {f.x,f.y} {f.z,f.w} = (none,i) ∧ key {f.x,f.z} {f.y,f.w} = (none,j) := by
  have h := valid f hf
  simp only [law,ite_eq_right ((pairOn_eq f).not.mpr hw)] at h
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,flagged_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb'⟩,ht⟩,h₁⟩,h₂⟩,hh⟩ := h
  rw [key_idx,key_idx]
  refine ⟨(idx f.x f.y f.z f.w).2,(idx f.x f.z f.y f.w).2,?_,?_,Prod.ext ha rfl,Prod.ext hb' rfl⟩
  · convert ht using 2
    unfold Pairs.profile
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp
  have hs (i : Split) (x : Bool) (h : x = (i == .xy)) : x = true ↔ i = .xy := by simp [h]
  have h₃ := hs _ _ h₁
  have h₄ := hs _ _ h₂
  rcases hh with (h|h)|h
  · simp [Frame.split,position,shows hb f h,h₃.mp h]
  · have hc := shows hb (Frame.cross f) h
    have hn : ¬f.Shows B := fun u => Frame.no_cross u hc
    have hx := h₃.not.mp (fun u => hn (shows hb f u))
    simp [Frame.split,position,hn,hx,h₄.mp h,hc]
  · have hc := shows hb (Frame.cross (Frame.flip f)) h
    have hn : ¬f.Shows B := fun u => Frame.no_other u hc
    have hn' : ¬(Frame.cross f).Shows B := fun u => Frame.no_both u hc
    have hx := h₃.not.mp (fun u => hn (shows hb f u))
    have hy := h₄.not.mp (fun u => hn' (shows hb (Frame.cross f) u))
    simp [Frame.split,position,hn,hn',hx,hy]

end LocusQuartets.Coupling
