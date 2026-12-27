module

public import MasnHardness.Frame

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

lemma rises (h : y ∈ routed W x) : whenAt x < whenAt y := by
  cases x with
  | split | fork => exact forward h
  | tap i b =>
    cases b
    · rw [routed,frame,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact later _ _
      · simp only [whenAt];omega
    · exact forward h
  | first i =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp only [whenAt,Fin.val_zero] <;> omega
  | step i r =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · unfold nextStep
      split
      next e => simp only [whenAt,adv_eq e]; omega
      next => simp only [whenAt];omega
    · simp only [whenAt];omega
  | join i r =>
    obtain rfl := mem_singleton.mp h
    unfold nextJoin
    split
    next e => simp only [whenAt,adv_eq e]; omega
    next => simp only [whenAt,Fin.val_zero]; omega
  | fan i j =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp only [via,whenAt];omega
    · unfold nextFan
      split
      next e => simp only [whenAt,adv_eq e];omega
      next => simp only [whenAt,Fin.val_zero];omega
  | receive j i =>
    obtain rfl := mem_singleton.mp h
    unfold nextReceive
    split
    next e => simp only [whenAt,adv_eq e];omega
    next => simp only [whenAt];omega
  | start i =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp only [whenAt,Fin.val_zero] <;> omega
  | rung i r b =>
    rw [routed,nextRung] at h
    split at h
    next e =>
      rw [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp only [whenAt,adv_eq e] <;> omega
    next =>
      obtain rfl := mem_singleton.mp h
      simp only [whenAt];omega
  | last i =>
    obtain rfl := mem_singleton.mp h
    simp [whenAt]
  | _ => contradiction

lemma routed_in (W : Switch q) (h : x ≠ split 0) :
    1 ≤ (goesIn W x).card ∧ (goesIn W x).card ≤ 2 := by
  have pair : ∀ y z : Arm q, 1 ≤ ({y,z} : Finset _).card ∧ ({y,z} : Finset _).card ≤ 2 := by
    intro y z
    by_cases m : y = z <;> simp [m]
  cases x with
  | split i =>
    have e : i ≠ 0 := fun e => h (congrArg split e)
    simp [goesIn,incomingBase,e]
  | rung j r b => by_cases k : r = 0 <;> simp [goesIn,k]
  | receive | join => exact pair _ _
  | _ => simp [goesIn,incomingBase]

lemma two_receive (W : Switch q) (j i : Slot q) : (goesIn W (receive j i)).card = 2 := by
  rw [goesIn]
  split
  next e =>
    subst i
    apply card_pair
    intro k
    obtain ⟨a,b⟩ := fan.inj k
    have eq := congrArg W.wires (show W.wires.symm (j,0) = (W.peer.symm j,Fin.last q) from Prod.ext a b)
    rw [W.wires.apply_symm_apply] at eq
    exact W.distinct (W.peer.symm j) (by rw [W.peer.apply_symm_apply];exact eq.symm)
  next => simp

lemma two_fan (W : Switch q) (i j : Slot q) : (routed W (fan i j)).card = 2 := by
  rw [routed]
  apply card_pair
  unfold nextFan
  split
  next => simp [via]
  next e =>
    obtain rfl := last_eq e
    intro g
    obtain ⟨a,b⟩ := receive.inj g
    exact W.distinct i (Prod.ext a b)

lemma tower_counts (W : Switch q) (x : Arm q) :
    ((∃ a, sign x = some a) ∧ (routed W x).card = 0) ∨
    ((goesIn W x).card = 2 ∧ (routed W x).card = 1) ∨ (routed W x).card = 2 := by
  cases x with
  | split | fork | first | start => right;right;simp [routed,straight]
  | tap i b =>
    cases b
    · right;right
      have n : backbone i ≠ first i := by unfold backbone; split <;> simp
      exact card_pair n
    · right;left;simp [routed,straight,goesIn,incomingBase]
  | step i r =>
    right;right
    unfold routed
    apply card_pair
    unfold nextStep
    split <;> simp
  | join i r =>
    right;left
    by_cases e : r = 0 <;> simp [routed,goesIn,e]
  | receive => exact Or.inr (Or.inl ⟨two_receive _ _ _,card_singleton _⟩)
  | fan => exact Or.inr (Or.inr (two_fan _ _ _))
  | rung i r b =>
    by_cases e : r.val < depth q
    · right;right;simp [routed,nextRung,e]
    · have k : r ≠ 0 := by
        rintro rfl
        exact e (by simp [depth])
      right;left;simp [goesIn,k,routed,nextRung,e]
  | last => right;left;simp [routed,goesIn]
  | _ => exact Or.inl ⟨⟨_,rfl⟩,rfl⟩

lemma active_all (W : Switch q) (x : Arm q) :
    active (fun _ => True) (routed W) x = routed W x := by simp [active]

def towerPlan (W : Switch q) : Blueprint (Arm q) (Option (Slot q)) where
  use := fun _ => True
  up := goesIn W
  dn := routed W
  rank := whenAt
  mark := sign
  root := split 0
  eq := fun _ _ => ⟨from_wire,to_wire⟩
  closed := fun _ _ _ _ => trivial
  lower := fun _ _ => rises
  rootUsed := trivial
  rootIn := by simp [goesIn,incomingBase]
  inDegree := fun _ _ => routed_in W
  outDegree := by
    intro x _
    rw [active_all]
    have := tower_counts W x
    omega
  sink := by
    intro x
    rw [active_all,true_and]
    constructor
    · rintro ⟨a,e⟩
      cases x <;> first | contradiction | rfl
    · intro g
      rcases tower_counts W x with h|h|h
      · exact h.1
      · omega
      · omega
  distinct := sign_unique
  reduced := by
    intro x _ h
    rw [active_all]
    have := tower_counts W x
    omega

def tower (W : Switch q) := (towerPlan W).graph

lemma tower_edge : Edge (tower W) x y ↔ y ∈ routed W x :=
  arrows_iff.trans (and_iff_right trivial)

lemma tower_from : Edge (tower W) x y ↔ x ∈ goesIn W y :=
  tower_edge.trans ⟨from_wire,to_wire⟩

lemma tower_labels (W : Switch q) : Labels (tower W) = univ := by
  ext a
  rw [labels_iff,iff_true_intro (mem_univ _),iff_true]
  cases a with
  | none => exact ⟨done,rfl⟩
  | some i => exact ⟨tip i,rfl⟩

set_option synthInstance.maxSize 1024 in
lemma tower_size (W : Switch q) :
    (tower W).vertices.card = 26*(q+1)^2 + 17*(q+1)+1 := by
  have eq : (tower W).vertices = univ := by
    change verticesOf (fun _ => True) = _
    simp [verticesOf]
  rw [eq,card_univ,← Fintype.card_congr (Arm.proxyTypeEquiv q)]
  repeat rw [Fintype.card_sum]
  repeat rw [Fintype.card_sigma]
  simp [Layer,Slot]
  unfold depth
  ring

end LiteralCase

end
end MasnHardnessChallenge
