module

public import EditRadius.Tiling
public import EditRadius.Framing

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem mobile_payload {W : Word} {A : Finset ℕ} {j k : ℕ} {m : List Event}
    (jk : j ≤ k) (kw : k ≤ W.length) (hm : legal k A j m) (hw : inside A W) :
    (part W j k m).length ≤ k-j+m.length ∧ inside A (part W j k m) := by
  constructor
  · simpa only [sl_length kw] using (part_path jk kw hm).band.2
  · refine (legal_sound (sl W j k) j A m ?_).2 ?_
    · rwa [sl_length kw, Nat.add_sub_of_le jk]
    · exact fun c hc => hw c (List.mem_of_mem_take (List.mem_of_mem_drop hc))

theorem mobile_step {W X : Word} {A K : Finset ℕ} {r i j k g : ℕ} {l m s : List Event}
    (h : Tiling W X A K r l i (m++s)) (hk : g ∈ K)
    (box : Box W r (edge W r g) (edge W r (g+1)) (cycleLen W r g) j k)
    (fit : zone W A r j k l m s) (ij : i ≤ j)
    (length : k-j+m.length ≤ slotLimit r) (pos : 0 < m.length)
    (room : ∀ e ∈ s, k+3*H r < e.pos) (hw : inside A W) :
    TileStep W X A K r l i m s k := by
  have jk := (box_size box).1
  have jw := jk.trans fit.jw
  have hm := (fit.widen le_rfl fit.ia fit.bj le_rfl).2.1
  have output : X = write 0 W (l++m++s) := by simpa using h.output
  have size : (l++m++s).length ≤ r := by simpa [Nat.add_assoc] using h.size
  refine ⟨⟨fit.jw, legal_join (Nat.zero_le _) jk fit.hl hm, fit.hu,
    fun e he => h.elig e (List.mem_append_right _ he), .inr room, output, ?_⟩, ?_⟩
  · rwa [← List.length_append]
  intro ss xs tail
  obtain ⟨count, labels, placedTail, rest, guard⟩ := tail
  let slot : Slot := ⟨true, g, k-j, part W j k m⟩
  have stop : j+slot.width = k := Nat.add_sub_of_le jk
  have valid : slot ∈ slotsOf W r K A := by
    obtain ⟨bound, letters⟩ := mobile_payload jk fit.jw hm hw
    exact mem_slot.mpr ⟨mobile_label hk, (Nat.le_add_right _ _).trans length,
      bound.trans length, letters⟩
  have start : canStart W r slot j := by
    have aj := (Nat.le_add_right _ _).trans box.lo
    have kb := (Nat.le_add_right _ _).trans box.hi
    have period := (Nat.add_le_add_left box.per.2.1 _).trans box.lo
    rw [canStart, stop]
    simp only [slot, ite_true]
    exact ⟨fit.jw, box.per, period.trans (jk.trans kb), aj, kb, box.zl, box.zr⟩
  refine ⟨slot::ss, j::xs, ?_, List.forall_mem_cons.mpr ⟨valid, labels⟩, ?_, ?_, ?_⟩
  · rw [List.length_cons, List.length_append]
    omega
  · rw [placed, stop]
    exact ⟨⟨ij, start, by simp⟩, placedTail⟩
  · rw [inst, stop, rest, part_earlier ij jw le_rfl (legal_join jk fit.jw hm fit.hu),
      part_join jk fit.jw le_rfl hm fit.hu, List.append_assoc]
  · rw [guarded, stop, ← part_more (Nat.zero_le _) ij jw h.hl]
    constructor
    · intro _ z n hz sz away hn
      rw [rest, output]
      exact fun t => carve_box box fit hz sz away size hn t
    · rw [part_join (Nat.zero_le _) jk fit.jw fit.hl hm] at guard
      exact guard

end EditRadius
