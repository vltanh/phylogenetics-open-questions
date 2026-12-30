module

public import LocusQuartets.Geometry
public import LocusQuartets.Experiment

@[expose] public noncomputable section

namespace LocusQuartets

open LocusQuartets.Geometry Root
open scoped Classical

namespace Frame

variable {α : Type*}

theorem flip_iff (f : Frame α) (T : Topology α) : (flip f).Shows T ↔ f.Shows T := by
  constructor <;> rintro ⟨A,hA,hx,hy,hz,hw⟩ <;> exact ⟨A,hA,hx,hy,hw,hz⟩

theorem one_of (f : Frame α) (T : Topology α) :
    f.Shows T ∨ (cross f).Shows T ∨ (cross (flip f)).Shows T :=
  T.resolved f.xz f.xw f.yz f.yw

theorem no_cross {f : Frame α} {T : Topology α} (h : f.Shows T) : ¬(cross f).Shows T :=
  Topology.Displays.not_cross h

theorem no_other {f : Frame α} {T : Topology α} (h : f.Shows T) :
    ¬(cross (flip f)).Shows T := Topology.Displays.not_flip h

theorem no_both {f : Frame α} {T : Topology α} (h : (cross f).Shows T) :
    ¬(cross (flip f)).Shows T := by
  rintro ⟨A,hA,hx,hw,hy,hz⟩
  exact Topology.Displays.not_flip (a := f.x) (b := f.z) (c := f.y) (d := f.w)
    h ⟨A,hA,hx,hw,hz,hy⟩

theorem witness {T U : Topology α} (h : T ≠ U) :
    ∃ f : Frame α, f.Shows T ∧ (cross f).Shows U := by
  by_contra! ha
  apply h
  apply T.equal_of_displays
  intro a b c d hab hcd hac had hbc hbd hd
  let f : Frame α := ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd⟩
  exact (f.one_of U).resolve_right
    (not_or.mpr ⟨ha f hd, ha (flip f) ((f.flip_iff T).mpr hd)⟩)

end Frame

variable {α : Type*}

theorem Frame.flip_weight (f : Frame α) (W : Weights α) :
    (Frame.flip f).weight W = f.weight W := by
  change W _ {f.w,f.z} = W _ {f.z,f.w}
  rw [Set.pair_comm f.w f.z]
  rfl

open LocusQuartets.Frame

variable [Finite α]

def partScore (W : Weights α) (T U : Topology α) :=
  ∑ f : Frame α, if f.Shows T ∧ (cross f).Shows U then f.weight W else 0

def agrees (W : Weights α) (T U : Topology α) :=
  ∑ f : Frame α, if f.Shows T ∧ f.Shows U then f.weight W else 0

theorem objective_eq (W : Weights α) (T U : Topology α) :
    objective W T = agrees W T U + partScore W T U + partScore W T U := by
  unfold objective agrees partScore
  let g := fun f : Frame α => if f.Shows T ∧ (cross f).Shows U then f.weight W else 0
  have he := Equiv.sum_comp (flip (α:=α)) g
  change _ = _ + (∑ f, g f) + ∑ f, g f
  conv => rhs; rhs; rw [← he]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [g,flip_iff,flip_weight]
  rcases f.one_of U with h | h | h
  · simp [h,no_cross h,no_other h]
  · simp [h,show ¬f.Shows U from fun he => no_cross he h,no_both h]
  · simp [h,show ¬f.Shows U from fun he => no_other he h,
      show ¬(cross f).Shows U from fun he => no_both he h]

theorem objective_sub (W : Weights α) (T U : Topology α) :
    objective W T - objective W U =
      2 * ∑ f : Frame α, if f.Shows T ∧ (cross f).Shows U then
        f.weight W - (cross f).weight W else 0 := by
  have hag : agrees W U T = agrees W T U := by
    simp only [agrees,and_comm]
  have hu : partScore W U T = ∑ f : Frame α,
      if f.Shows T ∧ (cross f).Shows U then (cross f).weight W else 0 := by
    unfold partScore
    rw [← Equiv.sum_comp cross (fun f : Frame α =>
      if f.Shows U ∧ (cross f).Shows T then f.weight W else 0)]
    exact Finset.sum_congr rfl fun f _ => if_congr and_comm rfl rfl
  rw [objective_eq W T U,objective_eq W U T,hag,hu,partScore]
  have sub (a b : ℝ) (P : Prop) [Decidable P] :
      (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) := by
    split <;> simp
  simp only [sub, Finset.sum_sub_distrib]
  ring

end LocusQuartets
