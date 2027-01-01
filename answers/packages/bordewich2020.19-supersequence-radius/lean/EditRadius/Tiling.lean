module

public import EditRadius.Explicit
public import EditRadius.Margins

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Tiling (W X : Word) (A K : Finset ℕ) (r : ℕ)
    (l : List Event) (i : ℕ) (s : List Event) : Prop where
  iw : i ≤ W.length
  hl : legal i A 0 l
  hs : legal W.length A i s
  elig : ∀ e ∈ s, tile W r e ∈ K
  place : i = 0 ∨ ∀ e ∈ s, i+3*H r < e.pos
  output : X = write 0 W (l++s)
  size : l.length+s.length ≤ r

structure TileStep (W X : Word) (A K : Finset ℕ) (r : ℕ)
    (l : List Event) (i : ℕ) (m s : List Event) (k : ℕ) : Prop where
  tail : Tiling W X A K r (l++m) k s
  join : ∀ ss xs, describes W X A K r (l++m) k s ss xs →
    ∃ vs ys, describes W X A K r l i (m++s) vs ys

theorem fixed_step {W X : Word} {A K : Finset ℕ} {r i : ℕ}
    {l m s : List Event} {u v : Event}
    (h : Tiling W X A K r l i (m++s))
    (block : RunOf Event.pos (3*H r) u v m) (gap : ∀ e ∈ s, v.pos+6*H r < e.pos)
    (near : ∃ e ∈ m, boundaryHit W r e) :
    ∃ k, TileStep W X A K r l i m s k := by
  let k := min (v.pos+1) W.length
  obtain ⟨_, hv, bounds, _⟩ := block.ends
  obtain ⟨hm, hs, _⟩ := legal_split.mp h.hs
  have events := (legal_iff.mp hm).1
  have ik : i ≤ k := le_min ((events v hv).1.trans (Nat.le_succ _)) h.iw
  have kw : k ≤ W.length := min_le_right ..
  have middle : legal k A i m := by
    refine legal_restrict hm fun e he => ⟨(events e he).1, le_min ?_ (events e he).2.1⟩
    exact Nat.add_le_add (bounds e he).2 (Bool.toNat_le e.read)
  have room (e) (he : e ∈ s) : k+3*H r < e.pos := by
    have := gap e he
    have pos : 0 < H r := by unfold H D; positivity
    unfold k
    omega
  have tail : legal W.length A k s := by
    refine legal_restrict hs fun e he => ⟨?_, ((legal_iff.mp hs).1 e he).2.1⟩
    exact (Nat.le_add_right ..).trans (room e he).le
  obtain ⟨elig, rest⟩ := List.forall_mem_append.mp h.elig
  have size := h.size
  rw [List.length_append] at size
  have labelsOK := nearby_labels block (by omega)
    (fun e he => (Nat.le_add_right ..).trans (events e he).2.1) elig near
  refine ⟨k, ⟨kw, legal_join (Nat.zero_le _) ik h.hl middle, tail, rest, .inr room,
    by simpa using h.output, by simpa [Nat.add_assoc] using size⟩, ?_⟩
  exact fun _ _ => fixed_prepend ik kw h.hl middle tail labelsOK

end EditRadius
