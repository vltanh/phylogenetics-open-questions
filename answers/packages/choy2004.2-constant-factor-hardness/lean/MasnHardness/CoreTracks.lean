module

public import MasnHardness.Live

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

namespace LiteralCase
open Arm

variable {q : ℕ} {W : Switch q} {i j k : Slot q} {r s : Layer q}
  {x y z : Arm q} {A B H : Finset (Slot q)} {S : Finset (Arm q)}
  {K : Finset (Option (Slot q))}

variable {N : Network (Arm q) (Option (Slot q))}

def Core (N : Network (Arm q) (Option (Slot q))) :=
  N.label done = some none ∧ (∀ i, N.label (tip i) = some (some i)) ∧
  (∀ x y, Edge (frameNet ∅) x y → Edge N x y)

lemma frame_core (q : ℕ) : Core (frameNet (univ : Finset (Slot q))) := by
  refine ⟨frame_tags.mpr ⟨trivial,rfl⟩,fun i => frame_tags.mpr ⟨mem_univ _,rfl⟩,?_⟩
  intro x y e
  obtain ⟨k,l⟩ := frame_edge.mp e
  refine frame_edge.mpr ⟨?_,l⟩
  cases y <;> trivial

lemma tower_core (W : Switch q) : Core (tower W) := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro x y e
  obtain ⟨k,l⟩ := frame_edge.mp e
  apply tower_edge.mpr
  cases x with
  | split | fork => exact l
  | tap i b =>
    cases b
    · rw [straight,frame,mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · simp [routed,frame]
      · contradiction
    · exact l
  | _ => contradiction

lemma core_split (i : Slot q) (b : Bool) : Edge (frameNet ∅) (split i) (fork i b) := by
  apply frame_edge.mpr
  cases b <;> simp [leanArm,straight]

lemma core_fork (i : Slot q) (b c : Bool) : Edge (frameNet ∅) (fork i b) (tap i c) := by
  apply frame_edge.mpr
  cases c <;> simp [leanArm,straight]

lemma core_tap (i : Slot q) (b : Bool) : Edge (frameNet ∅) (tap i b) (backbone i) := by
  apply frame_edge.mpr
  refine ⟨by unfold backbone; split <;> trivial,?_⟩
  cases b <;> simp [straight,frame]

lemma split_to_end (i : Slot q) : Reach (frameNet ∅) (split i) done := by
  refine .head (core_split i false) (.head (core_fork _ _ false) (.head (core_tap _ _) ?_))
  unfold backbone
  split
  next h => exact split_to_end (advance i)
  next => exact .refl
termination_by q-i.val
decreasing_by rw [adv_eq (i:=i) (by assumption)];omega

lemma tap_to_end (i : Slot q) (b : Bool) : Reach (frameNet ∅) (tap i b) done := by
  refine .head (core_tap i b) ?_
  unfold backbone
  split
  · exact split_to_end _
  · exact .refl

lemma core_persist (c : Core N) (p : Pruned N K S) (d : none ∈ K) :
    (frameNet ∅).vertices ⊆ S := by
  have e := c.2.2
  apply survive p
  · intro x m
    have k := framed.mp m
    have f : Reach (frameNet ∅) x done := by
      cases x with
      | split i => exact split_to_end i
      | fork i b => exact .head (core_fork i b false) (tap_to_end _ _)
      | tap i b => exact tap_to_end i b
      | done => exact .refl
      | _ => contradiction
    exact live_parent (f.lift id e) (selected c.1 d)
  · intro x m
    have k := framed.mp m
    cases x with
    | split i =>
      exact Or.inr (Or.inl ⟨_,framed.mpr (by trivial),_,framed.mpr (by trivial),
        e _ _ (core_split i false),e _ _ (core_split i true),by simp⟩)
    | fork i b =>
      exact Or.inr (Or.inl ⟨_,framed.mpr (by trivial),_,framed.mpr (by trivial),
        e _ _ (core_fork i b false),e _ _ (core_fork i b true),by simp⟩)
    | tap i b =>
      exact Or.inr (Or.inr ⟨_,framed.mpr (by trivial),_,framed.mpr (by trivial),
        e _ _ (core_fork i false b),e _ _ (core_fork i true b),by simp⟩)
    | done => exact Or.inl ⟨_,c.1⟩
    | _ => contradiction

lemma core_included (c : Core N) (p : Pruned N (chosen A) S)
    (direct : ∀ i ∈ A, Link N S (tap i false) (tip i)) : included N S (frameNet A) := by
  have base := core_persist c p (chosen_end _)
  refine ⟨id,?_,Function.injective_id.injOn,?_,?_⟩
  · intro x h
    have g := framed.mp h
    cases x with
    | tip i => exact keep p (c.2.1 i) (chosen_mem.mpr g)
    | _ => first | contradiction | exact base (framed.mpr trivial)
  · intro x a h
    have g := (frame_tags.mp h).2
    cases a with
    | none =>
      have m : x = done := sign_unique g rfl
      subst x
      exact c.1
    | some i =>
      have m : x = tip i := sign_unique g rfl
      subst x
      exact c.2.1 i
  · intro x y e
    obtain ⟨m,n⟩ := frame_edge.mp e
    cases y with
    | tip i =>
      obtain rfl := mem_singleton.mp (base_edges.mp n)
      exact direct _ m
    | _ => first | contradiction | exact .edge (c.2.2 _ _ (frame_edge.mpr ⟨trivial,n⟩))

lemma row_clear (g : Free W A) (m : i ∈ A) (r : Layer q) :
    Tunnel (tower W) (chosen A) (tip i)
      (if r = 0 then first i else step i (retreat r)) (step i r) := by
  refine .step (z:=nextStep i r) ?_ (tower_edge.mpr (by simp [routed])) ?_ ?_
  · intro v e
    exact mem_singleton.mp (tower_from.mp e)
  · intro v gv e
    have p := tower_edge.mp e
    rw [routed,mem_insert,mem_singleton] at p
    exact p.resolve_right (fun n => dead g m _ (n ▸ gv))
  · unfold nextStep
    split
    next h =>
      have k := row_clear g m (advance r)
      rw [ite_eq_right (adv_ne h),ret_adv h] at k
      exact k
    next => exact .here _
termination_by depth q-r.val
decreasing_by rw [adv_eq (i:=r) (by assumption)];omega

lemma arm_clear (g : Free W A) (m : i ∈ A) :
    Tunnel (tower W) (chosen A) (tip i) (tap i false) (first i) := by
  refine .step (z:=step i 0) ?_ (tower_edge.mpr (by simp [routed])) ?_ ?_
  · intro v e
    exact mem_singleton.mp (tower_from.mp e)
  · intro v gv e
    have p := tower_edge.mp e
    rw [routed,mem_insert,mem_singleton] at p
    exact p.resolve_right (fun n => dead g m _ (n ▸ gv))
  · simpa using row_clear g m 0

lemma restricted_tower (g : Free W A) (p : Normalized (tower W) (chosen A) S) :
    included (tower W) S (frameNet A) := by
  refine core_included (tower_core W) p.1 ?_
  intro i m
  have b := core_persist (tower_core W) p.1 (chosen_end _)
  exact (arm_clear g m).direct p (keep p.1 (mark_tip _) (chosen_mem.mpr m))
    (tower_edge.mpr (by simp [routed,frame])) (Or.inl ⟨b (framed.mpr trivial),rfl⟩)

lemma restricted_frame (p : Normalized (frameNet univ) (chosen A) S) :
    included (frameNet univ) S (frameNet A) := by
  refine core_included (frame_core _) p.1 ?_
  intro i _
  exact .edge (frame_edge.mpr ⟨mem_univ _,by simp [straight,frame]⟩)

end LiteralCase

end
end MasnHardnessChallenge
