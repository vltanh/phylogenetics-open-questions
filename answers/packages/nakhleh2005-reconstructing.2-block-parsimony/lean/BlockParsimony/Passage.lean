module

public import BlockParsimony.Schedule

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I : Type} {g : Net V} {vs : List V} {b : Passage V}
variable {v : V} {s : Switch V} {x : V → A}

theorem SingleExit.bill (h : SingleExit b g vs) (d : A → A → ℕ)
    (s : Switch V) (x : V → A) :
    energy g d vs.toFinset s x = energy g d ((b.keep vs).erase b.toNode) s x +
      (energy g d b.interior s x + arc g d s x b.toNode) := by
  have hs := sum_sdiff (f:=arc g d s x) h.subset
  have he := add_sum_erase (b.keep vs) (arc g d s x) h.endpt
  change energy g d (b.keep vs) s x + energy g d b.interior s x =
    energy g d vs.toFinset s x at hs
  change _ + energy g d ((b.keep vs).erase b.toNode) s x =
    energy g d (b.keep vs) s x at he
  omega

theorem SingleExit.reduced (h : SingleExit b g vs) (d : A → A → ℕ)
    (s : Switch V) (x : V → A) :
    energy (bypass b g) d (b.keep vs) s x =
    energy g d ((b.keep vs).erase b.toNode) s x +
      (if b.fromNode = g.sink then 0 else d (x b.toNode) (x b.fromNode)) := by
  unfold energy
  rw [←add_sum_erase _ _ h.endpt,add_comm]
  congr 1
  · exact sum_congr rfl fun u hu => by simp [arc,bypass,(mem_erase.mp hu).1]
  · simp [arc,bypass]

theorem SingleExit.left (h : SingleExit b g vs) (hs : b.fromNode ≠ g.sink)
    (hz : energy g mismatch b.interior s x = 0) :
    ∀ u ∈ b.interior, x u = x b.fromNode := by
  have go : ∀ u ∈ vs, u ∈ b.interior → x u = x b.fromNode := by
    refine h.order.induce (fun u => u ∈ b.interior → x u = x b.fromNode) ?_
    intro u _ ih hu
    have hc : arc g mismatch s x u = 0 := by
      exact Nat.eq_zero_of_le_zero
        ((single_le_sum (f:=arc g mismatch s x) (fun _ _ => Nat.zero_le _) hu).trans hz.le)
    rcases h.incoming _ hu (s u) with hp|hp
    · have hv := List.mem_toFinset.mp (h.subset hp)
      exact (arc_zero (fun e => h.order.free (e ▸ hv)) hc).trans (ih _ hv hp)
    · exact (arc_zero (fun e => hs (hp.symm.trans e)) hc).trans (congrArg x hp)
  exact fun _ hu => go _ (List.mem_toFinset.mp (h.subset hu)) hu

theorem SingleExit.short (h : SingleExit b g vs) (s : Switch V) (x : V → A) :
    energy (bypass b g) mismatch (b.keep vs) s x ≤ energy g mismatch vs.toFinset s x := by
  rw [h.reduced,h.bill]
  refine Nat.add_le_add_left ?_ _
  split
  · exact Nat.zero_le _
  rename_i hs
  by_cases hz : energy g mismatch b.interior s x = 0
  · have hp := h.bridge (s b.toNode)
    have hn : g.parent b.toNode (s b.toNode) ≠ g.sink :=
      fun e => h.order.free (e ▸ List.mem_toFinset.mp (h.subset hp))
    simp [hz,arc,hn,h.left hs hz _ hp]
  · exact (bit_le _).trans (by omega)

theorem SingleExit.long (h : SingleExit b g vs) (s : Switch V) (x : V → A) :
    energy g mismatch vs.toFinset s (stretch b g x) =
      energy (bypass b g) mismatch (b.keep vs) s x := by
  have hf : b.toNode ∉ b.interior := (mem_sdiff.mp h.endpt).2
  have hz : energy g mismatch b.interior s (stretch b g x) = 0 := by
    unfold energy
    refine sum_eq_zero fun u hu => ?_
    rcases h.incoming u hu (s u) with hp|hp
    · simp [arc,stretch,hp,hu,mismatch,bit]
    · by_cases he : b.fromNode = g.sink
      · simp [arc,hp,he]
      · simp [arc,stretch,hp,hu,mismatch,bit,he,h.source]
  rw [h.bill,h.reduced,hz,zero_add]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    obtain ⟨hne,hk⟩ := mem_erase.mp hu
    have hp := h.separate u hk hne (s u)
    simp [arc,stretch,hp,(mem_sdiff.mp hk).2]
  · have hp := h.bridge (s b.toNode)
    have hn : g.parent b.toNode (s b.toNode) ≠ g.sink :=
      fun e => h.order.free (e ▸ List.mem_toFinset.mp (h.subset hp))
    by_cases he : b.fromNode = g.sink <;>
      simp [arc,stretch,hp,hn,hf,he,mismatch,bit]

variable [Fintype I]

theorem SingleExit.words (h : SingleExit b g vs) (w : I → ℕ) (s : Switch V)
    (x : V → I → A) :
    energy (bypass b g) (distance w) (b.keep vs) s x ≤ energy g (distance w) vs.toFinset s x ∧
    energy g (distance w) vs.toFinset s (stretch b g x) =
      energy (bypass b g) (distance w) (b.keep vs) s x := by
  simp only [split_energy]
  constructor
  · exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h.short s (fun v => x v i))
  · refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    have he : (fun v => stretch b g x v i) = stretch b g (fun v => x v i) := by
      funext v
      simp only [stretch]
      split_ifs <;> rfl
    rw [he,h.long]

theorem SingleExit.suppress [Nonempty A] (h : SingleExit b g vs)
    (w : I → ℕ) (fixed : V → Prop) (hf : ∀ v ∈ b.interior, ¬fixed v) (X : V → I → A) :
    BlockOpt g (distance w) vs.toFinset fixed X =
    BlockOpt (bypass b g) (distance w) (b.keep vs) fixed X := by
  unfold BlockOpt
  apply Nat.le_antisymm
  · refine le_mn fun s => le_mn fun y => (mn_le _ s).trans
      ((mn_le _ (stretch b g (patch fixed X y))).trans ?_)
    have he : patch fixed X (stretch b g (patch fixed X y)) = stretch b g (patch fixed X y) := by
      funext v
      by_cases hv : fixed v
      · have hn : v ∉ b.interior := fun e => hf _ e hv
        simp [patch,stretch,hv,hn]
      · simp [patch,hv]
    rw [he,(h.words w s _).2]
  · exact le_mn fun s => le_mn fun y =>
      (mn_le _ s).trans ((mn_le _ y).trans (h.words w s _).1)

end
end BlockParsimony
