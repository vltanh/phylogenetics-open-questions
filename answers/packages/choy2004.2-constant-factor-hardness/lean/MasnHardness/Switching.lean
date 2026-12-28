module

public import MasnHardness.Rig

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

lemma base_edges : y ∈ straight x ↔ x ∈ incomingBase y := by
  constructor
  · cases x with
    | tap i b =>
      intro h
      have l : tap i b ∈ incomingBase (backbone i) := by
        by_cases k : i.val < q
        · cases b <;> simp [backbone,k,incomingBase,adv_ne k,ret_adv k]
        · cases b <;> simp [backbone,last_eq k,incomingBase]
      cases b
      · rw [straight,frame,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact l
        · simp [incomingBase]
      · obtain rfl := mem_singleton.mp h
        exact l
    | fork i b =>
      intro h
      rw [straight,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> cases b <;> simp [incomingBase]
    | split i =>
      intro h
      rw [straight,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [incomingBase]
    | _ => simp [straight]
  · cases y with
    | split i =>
      by_cases k : i = 0
      · simp [k,incomingBase]
      intro h
      rw [incomingBase,ite_eq_right k,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [straight,backbone,ret_lt k,adv_ret k,frame]
    | fork i b =>
      intro h
      obtain rfl := mem_singleton.mp h
      cases b <;> simp [straight]
    | tap i b =>
      intro h
      rw [incomingBase,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> cases b <;> simp [straight]
    | done =>
      intro h
      rw [incomingBase,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [straight,backbone,frame]
    | tip i =>
      intro h
      obtain rfl := mem_singleton.mp h
      simp [straight,frame]
    | _ => simp [incomingBase]

lemma from_wire (h : y ∈ routed W x) : x ∈ goesIn W y := by
  cases x with
  | split i =>
    change y ∈ straight (split i) at h
    rw [straight,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [goesIn,incomingBase]
  | fork i b =>
    change y ∈ straight (fork i b) at h
    rw [straight,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> cases b <;> simp [goesIn,incomingBase]
  | tap i b =>
    have l : tap i b ∈ goesIn W (backbone i) := by
      by_cases k : i.val < q
      · cases b <;> simp [backbone,k,goesIn,incomingBase,adv_ne k,ret_adv k]
      · cases b <;> simp [backbone,last_eq k,goesIn,incomingBase]
    cases b
    · rw [routed,frame,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact l
      · simp [goesIn]
    · obtain rfl := mem_singleton.mp h
      exact l
  | first i =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [goesIn]
  | step i r =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · by_cases e : r.val < depth q
      · simp [nextStep,e,goesIn,adv_ne e,ret_adv e]
      · simp [nextStep,last_eq e,goesIn]
    · simp [goesIn]
  | join i r =>
    rw [routed,mem_singleton] at h
    subst y
    by_cases e : r.val < depth q
    · simp [nextJoin,e,goesIn,adv_ne e,ret_adv e]
    · simp [nextJoin,last_eq e,goesIn]
  | fan i j =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [goesIn,via]
    · by_cases e : j.val < q
      · simp [nextFan,e,goesIn,adv_ne e,ret_adv e]
      · simp [nextFan,last_eq e,goesIn]
  | receive j i =>
    rw [routed,mem_singleton] at h
    subst y
    by_cases e : i.val < q
    · simp [nextReceive,e,goesIn,adv_ne e,ret_adv e]
    · simp [nextReceive,last_eq e,goesIn]
  | start j =>
    rw [routed,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [goesIn]
  | rung j r b =>
    by_cases e : r.val < depth q
    · rw [routed,nextRung,ite_eq_left e,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> cases b <;> simp [goesIn,adv_ne e,ret_adv e]
    · rw [routed,nextRung,ite_eq_right e,mem_singleton] at h
      subst y
      cases b <;> simp [goesIn,last_eq e]
  | last =>
    rw [routed,mem_singleton] at h
    subst y
    simp [goesIn]
  | _ => contradiction

lemma to_wire (h : x ∈ goesIn W y) : y ∈ routed W x := by
  cases y with
  | split i =>
    by_cases k : i = 0
    · simp [goesIn,incomingBase,k] at h
    · change x ∈ incomingBase (split i) at h
      rw [incomingBase,ite_eq_right k,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [routed,straight,backbone,ret_lt k,adv_ret k,frame]
  | fork i b =>
    obtain rfl := mem_singleton.mp h
    cases b <;> simp [routed,straight]
  | tap i b =>
    change x ∈ incomingBase (tap i b) at h
    rw [incomingBase,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> cases b <;> simp [routed,straight]
  | done =>
    change x ∈ incomingBase (.done (q:=q)) at h
    rw [incomingBase,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [routed,straight,backbone,frame]
  | tip i =>
    rw [goesIn,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [routed,nextStep]
  | first i =>
    obtain rfl := mem_singleton.mp h
    simp [routed,frame]
  | step i r =>
    rw [goesIn,mem_singleton] at h
    subst x
    by_cases e : r = 0
    · simp [e,routed]
    · simp [e,routed,nextStep,ret_lt e,adv_ret e]
  | join i r =>
    rw [goesIn,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [routed]
    by_cases e : r = 0
    · simp [e,routed]
    · simp [e,routed,nextJoin,ret_lt e,adv_ret e]
  | fan i j =>
    rw [goesIn,mem_singleton] at h
    subst x
    by_cases e : j = 0
    · simp [e,routed,nextJoin]
    · simp [e,routed,nextFan,ret_lt e,adv_ret e]
  | receive j i =>
    rw [goesIn,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [routed,via]
    by_cases e : i = 0
    · simp [e,routed,nextFan]
    · simp [e,routed,nextReceive,ret_lt e,adv_ret e]
  | start j =>
    obtain rfl := mem_singleton.mp h
    simp [routed,nextReceive]
  | rung j r b =>
    by_cases e : r = 0
    · rw [goesIn,ite_eq_left e,mem_singleton] at h
      subst x
      cases b <;> simp [e,routed]
    · rw [goesIn,ite_eq_right e,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> cases b <;> simp [routed,nextRung,ret_lt e,adv_ret e]
  | last j =>
    rw [goesIn,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [routed,nextRung]

end LiteralCase

end
end MasnHardnessChallenge
