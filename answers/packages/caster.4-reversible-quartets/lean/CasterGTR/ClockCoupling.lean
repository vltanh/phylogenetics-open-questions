module

public import CasterGTR.Limit
import Mathlib.Tactic.FinCases

/-! # Coupling the quartet clocks to rooted coalescent trees

The rooted tree uses positions 0 and 1 for the cherry, 2 for the other
ingroup leaf and 3 for the outgroup. The compact sampler uses taxon
labels and numbers the choices by the resulting unrooted split.
-/

@[expose] public noncomputable section

open Wastral
namespace CasterGTR.History.Coupling

def distance (g : Raw) (i j : Leaves) : ℝ :=
  g.2.1 i + g.2.1 j + if mate i g.1 = j then 0 else g.2.2

def offset (b : Bool) : Fin 3 := if b then 0 else 1

def label (b : Bool) (o : Leaves) : Leaves → Leaves :=
  ![mate o (offset b + 2), mate o (offset b + 1), mate o (offset b), o]

theorem labels_bijective : ∀ b o, Function.Bijective (label b o) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

private theorem label_mate : ∀ b o i q, label b o (mate i q) = mate (label b o i) (offset b + q) := by
  decide

private theorem inj (b : Bool) (o i j : Leaves) :
    label b o i = label b o j ↔ i = j := (labels_bijective b o).1.eq_iff

def rotate (b : Bool) : Fin 6 → Fin 6 :=
  if b then id else ![1,2,0,4,5,3]

private theorem rotate_split : ∀ b k, Fin.ofNat 3 (rotate b k).val =
    offset b + Fin.ofNat 3 k.val := by decide

private theorem rotate_side : ∀ b k, ((rotate b k).val < 3) ↔ k.val < 3 := by decide

def move (b : Bool) (o : Leaves) (g g' : Raw) : Prop :=
  g'.1 = offset b + g.1 ∧ (∀ i, g'.2.1 (label b o i) = g.2.1 i) ∧ g'.2.2 = g.2.2

variable {b : Bool} {o : Leaves} {g g' : Raw}

theorem move.distance_eq (hm : move b o g g') (i j : Leaves) :
    distance g' (label b o i) (label b o j) = distance g i j := by
  simp only [distance, hm.1, hm.2.1, hm.2.2, ← label_mate, inj]

private theorem move.attach_eq (hm : move b o g g') {s s' : Leaves → ℝ}
    (hs : ∀ i, s' (label b o i) = s i) (x : ℝ) :
    move b o (attach g s x) (attach g' s' x) := by
  exact ⟨hm.1,fun i => congrArg₂ (· + ·) (hs i) (hm.2.1 i),congrArg (x + ·) hm.2.2⟩

def switches (b : Bool) (ω : Sources) : Sources :=
  (ω.1,ω.2.1,fun n => rotate b (ω.pick4 n))

private theorem last_three (b : Bool) (o i j : Leaves) (q : Fin 3) (r : ℝ) (ω : Sources) :
    move b o (lastThree q i j r ω)
      (lastThree (offset b + q) (label b o i) (label b o j) r (switches b ω)) := by
  exact ⟨rfl,fun x => by simp only [lastThree,inj]; rfl,rfl⟩

private theorem mate3 (b : Bool) (o : Leaves) (q : Fin 3) :
    mate o (offset b + q) = label b o (mate 3 q) := (label_mate b o 3 q).symm

private theorem last_four (b : Bool) (o : Leaves) (r : ℝ) (ω : Sources) :
    move b o (lastFour 3 r ω) (lastFour o r (switches b ω)) := by
  have hr : (switches b ω).pick4 2 = rotate b (ω.pick4 2) := rfl
  dsimp only [lastFour]
  rw [hr, rotate_split]
  simp only [rotate_side, add_assoc, mate3]
  split
  · exact (last_three b o 3 _ _ _ _).attach_eq (fun _ => rfl) _
  · exact (last_three b o _ _ _ _ _).attach_eq (fun _ => rfl) _

private theorem moved_shift {s s' : Leaves → ℝ} (hs : ∀ i, s' (label b o i) = s i)
    (j : Leaves) (x : ℝ) :
    ∀ i, shift s' (label b o j) x (label b o i) = shift s j x i := by
  intro i
  simp [shift,hs,inj]

private theorem moved_ingroup {s s' : Leaves → ℝ} (hs : ∀ i, s' (label b o i) = s i)
    (x : ℝ) : ∀ i, ingroup s' o x (label b o i) = ingroup s 3 x i := by
  intro i
  have ho : label b o i = o ↔ i = 3 := inj b o i 3
  simp [ingroup,hs,ho]

private theorem moved_finish {s s' : Leaves → ℝ} (hs : ∀ i, s' (label b o i) = s i)
    (q : Fin 3) (x r t w : ℝ) (ω : Sources) :
    move b o (finish 3 q s x r t w ω)
      (finish o (offset b + q) s' x r t w (switches b ω)) := by
  dsimp only [finish]
  rw [mate3]
  split
  · exact ⟨rfl,moved_shift (moved_shift hs (mate 3 q) _) 3 _,rfl⟩
  · exact (last_three b o 3 _ _ _ _).attach_eq (moved_shift hs _ _) _

def rotateDraw (b : Bool) (a : Draw) : Draw :=
  (a.1,a.2.1,a.2.2.1,offset b + a.2.2.2.1,switches b a.2.2.2.2)

theorem moved_draw (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h : ℝ) (a : Draw) :
    move b o (draw true 3 (v ∘ label b o) r τ T h a)
      (draw b o v r τ T h (rotateDraw b a)) := by
  let resolvedTips (d : Bool) (p : Leaves) (u : Leaves → ℝ)
      (r τ T h z : ℝ) (i : Leaves) : ℝ :=
    if i = p then u i * (τ+T) else
      if i = mate p (offset d) then u i * τ else u i * (τ-h) + r * min z h
  have hs : ∀ i, resolvedTips b o v r τ T h a.1 (label b o i) =
      resolvedTips true 3 (v ∘ label b o) r τ T h a.1 i := by
    intro i
    have ho : label b o i = o ↔ i = 3 := inj b o i 3
    have hq : label b o i = mate o (offset b) ↔ i = mate 3 0 := inj b o i (mate 3 0)
    simp only [resolvedTips, ho, hq, Function.comp_apply]
    rfl
  dsimp only [draw, rotateDraw, boundary]
  split
  · have h0 := moved_finish hs 0 (r*(h-a.1)) r T a.2.2.1 a.2.2.2.2
    rw [add_zero] at h0
    exact h0
  · split
    · exact moved_finish (moved_ingroup hs _) _ _ _ _ _ _
    · exact (last_four b o _ _).attach_eq (moved_ingroup hs _) _

end CasterGTR.History.Coupling
