module

public import GhostTransfer.Clock

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Sketch

variable {I} (A : Sketch I)

@[simp] theorem next_mem {x y : Site A.height V S} :
    y ∈ A.host.nexts x ↔ A.host.edge x y := by simp [Host.nexts]

@[simp] theorem prev_mem {x y : Site A.height V S} :
    x ∈ A.host.prev y ↔ A.host.edge x y := by simp [Host.prev]

@[simp] theorem live_mem {x : Site A.height V S} :
    x ∈ A.host.nodes ↔ A.live x := by simp [host]

omit [Fintype S] in
theorem live_entry (v : V) : A.live (A.entry v) := by
  rcases A.entry_cases v with ⟨he,_⟩|⟨u,w,he,hu,_⟩
  · rw [he,base]
    split <;> simp_all [live]
  · rw [he]
    exact hu

omit [Fintype S] in
theorem live_aim (v : V) : A.live (A.aim v) := by
  unfold aim
  split
  · rename_i u h
    exact (A.front_inner h).2.2
  · unfold terminal
    split <;> simp_all [live]

theorem ends (x y : Site A.height V S) (e : A.host.edge x y) :
    x ∈ A.host.nodes ∧ y ∈ A.host.nodes := by
  rw [A.live_mem,A.live_mem]
  rcases e with ⟨i,ha,rfl,rfl⟩|⟨v,rfl,rfl⟩|⟨s,h,rfl,rfl⟩
  · refine ⟨?_,ha⟩
    unfold previousGate
    split <;> simp [live,ha]
  · exact ⟨A.live_entry v,A.live_aim v⟩
  · exact ⟨h,trivial⟩

theorem plant_in : A.host.prev .plant = ∅ := by
  ext x
  simp only [A.prev_mem,notMem_empty,iff_false]
  rintro (⟨_,_,_,h⟩|⟨v,_,h⟩|⟨s,_,_,h⟩)
  · contradiction
  · exact A.aim_no_plant _ h.symm
  · contradiction

theorem crown_in (h : active I) (i : Fin (A.height+1)) :
    A.host.prev (.crown i) = {A.previousGate i} := by
  ext x
  rw [A.prev_mem,mem_singleton]
  constructor
  · rintro (⟨j,_,rfl,e⟩|⟨v,_,e⟩|⟨s,_,_,e⟩)
    · cases e
      rfl
    · exact (A.aim_no_crown _ _ e.symm).elim
    · contradiction
  · exact fun e => .inl ⟨i,h,e,rfl⟩

theorem branch_in {u : V} (h : Retain I A.front u) :
    A.host.prev (.branch u) = {A.entry u} := by
  ext x
  simp [A.to_branch,h]

theorem species_in (s : S) : (A.host.prev (.species s)).card = 1 := by
  by_cases h : 2 ≤ (A.sources s).card
  · have eq : A.host.prev (.species s) = {.hybrid s} := by
      ext x
      simp [A.to_species,h]
    rw [eq,card_singleton]
  · have eq : A.host.prev (.species s) = A.sources s := by
      ext x
      simp [A.to_species,h]
    rw [eq]
    have := A.sources_pos s
    omega

theorem hybrid_in {s : S} (h : 2 ≤ (A.sources s).card) :
    A.host.prev (.hybrid s) = A.sources s := by
  ext x
  simp [A.to_hybrid,h]

theorem branch_out {u : V} (h : Retain I A.front u) :
    2 ≤ (A.host.nexts (.branch u)).card := by
  obtain ⟨v,w,ev,ew,hne⟩ := show Retain I A.front u from h
  refine one_lt_card.mpr ⟨A.aim v, A.next_mem.mpr ?_, A.aim w, A.next_mem.mpr ?_, A.aim_diff hne⟩
  · rw [← A.enter_step h ev]
    exact A.wire_in v
  · rw [← A.enter_step h ew]
    exact A.wire_in w

theorem crown_out (h : active I) (i : Fin (A.height+1)) :
    2 ≤ (A.host.nexts (.crown i)).card := by
  have top : ∀ z, Top I z → A.level z = i → A.host.edge (.crown i) (A.aim z) := by
    intro z hz he
    simpa only [A.enter_top hz,base,ite_eq_left h,he] using A.wire_in z
  by_cases eq : i = 0
  · subst i
    obtain ⟨v,w,hv,hw,ev,ew,diff⟩ := A.pair h
    exact one_lt_card.mpr ⟨A.aim v,A.next_mem.mpr (top v hv ev),A.aim w,
      A.next_mem.mpr (top w hw ew), A.aim_diff diff⟩
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => eq (Fin.ext e))
  obtain ⟨v,tv,ev⟩ := A.cover h i pos
  let j : Fin (A.height+1) := ⟨i.val-1,by omega⟩
  refine one_lt_card.mpr ⟨A.aim v,A.next_mem.mpr (top v tv ev),.crown j,
    A.next_mem.mpr (.inl ⟨j,h,?_,rfl⟩),A.aim_no_crown v j⟩
  have lt : j.val < A.height := show i.val-1 < A.height by omega
  rw [previousGate,dite_eq_left lt]
  exact congrArg Site.crown (Fin.ext (show i.val = i.val-1+1 by omega))

theorem hybrid_out {s : S} (h : 2 ≤ (A.sources s).card) :
    A.host.nexts (.hybrid s) = {.species s} := by
  ext x
  rw [A.next_mem,mem_singleton]
  constructor
  · rintro (⟨i,_,e,_⟩|⟨v,e,_⟩|⟨t,_,e,hx⟩)
    · unfold previousGate at e
      split at e <;> contradiction
    · exact (A.entry_no_hybrid v _ e.symm).elim
    · cases e
      exact hx
  · exact fun e => .inr (.inr ⟨s,h,rfl,e⟩)

theorem species_out (s : S) : A.host.nexts (.species s) = ∅ := by
  ext x
  simp only [A.next_mem,notMem_empty,iff_false]
  rintro (⟨i,_,h,_⟩|⟨v,h,_⟩|⟨t,_,h,_⟩)
  · unfold previousGate at h
    split at h <;> contradiction
  · exact A.entry_no_species _ _ h.symm
  · contradiction

theorem stem (hs : 2 ≤ Fintype.card S) :
    ∃ x, A.host.nexts .plant = {x} ∧ (A.host.prev x).card = 1 ∧ 2 ≤ (A.host.nexts x).card := by
  by_cases ha : active I
  · let last : Fin (A.height+1) := ⟨A.height,by omega⟩
    refine ⟨.crown last,?_,by rw [A.crown_in ha,card_singleton],A.crown_out ha last⟩
    ext x
    rw [A.next_mem,mem_singleton]
    constructor
    · rintro (⟨i,_,e,rfl⟩|⟨v,e,_⟩|⟨s,_,e,_⟩)
      · unfold previousGate at e
        split at e
        · contradiction
        · rename_i h
          exact congrArg Site.crown (Fin.ext (show i.val = A.height by omega))
      · unfold entry base at e
        split at e <;> simp_all
      · contradiction
    · intro h
      refine .inl ⟨last,ha,?_,h⟩
      simp [previousGate,last]
  · obtain ⟨z,hz⟩ := A.single_top ha hs
    have kept := (A.front_inner hz).2.2
    refine ⟨.branch z,?_,by rw [A.branch_in kept,card_singleton],A.branch_out kept⟩
    ext x
    rw [A.next_mem,mem_singleton]
    constructor
    · rintro (⟨_,h,_⟩|⟨v,e,rfl⟩|⟨s,_,e,_⟩)
      · contradiction
      · rcases A.entry_cases v with ⟨_,w,hw,_,he⟩|⟨u,w,hu,_⟩
        · have hr := hw.resolve_right (fun h => ha ⟨w,h⟩)
          rw [aim,← he,hr,hz]
        · rw [hu] at e
          contradiction
      · contradiction
    · rintro rfl
      have ht := A.enter_top (v := I.root) (.inl rfl)
      simpa only [ht,base,ite_eq_right ha,aim,hz] using A.wire_in I.root

end Sketch

end
end GhostTransfer
