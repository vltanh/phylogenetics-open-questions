module

public import LongEdgeParsimony.Defs

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

theorem unsigned_complete {M : ℕ} (g : Genome M) :
    (g.val.map Prod.fst).toFinset = univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup g.property.1, List.length_map, g.property.2, Fintype.card_fin]

theorem unsigned_perm {M : ℕ} (g h : Genome M) :
    List.Perm (g.val.map Prod.fst) (h.val.map Prod.fst) :=
  List.perm_of_nodup_nodup_toFinset_eq g.property.1 h.property.1
    ((unsigned_complete g).trans (unsigned_complete h).symm)

theorem circular_refl {M : ℕ} (g : Genome M) : SameCircular g g := by
  exact .inl ⟨0, by simp, by simp⟩

private theorem rotation_ok {M : ℕ} (x y : List (Signed M)) (h : WordOK (x ++ y)) :
    WordOK (y ++ x) := by
  have hp := (List.perm_append_comm (l₁ := x) (l₂ := y))
  exact ⟨(hp.map _).nodup h.1, hp.length_eq.symm.trans h.2⟩

private theorem circular_rotate {M : ℕ} (g h : Genome M) (x y : List (Signed M))
    (hg : g.val = x ++ y) (hh : h.val = y ++ x) : SameCircular g h := by
  refine .inl ⟨x.length, by simp [hg], ?_⟩
  rw [hg, hh, List.take_left, List.drop_left]

theorem reversed_valid {M : ℕ} (p x s : List (Signed M))
    (h : WordOK (p ++ x ++ s)) : WordOK (p ++ ReverseSigned x ++ s) := by
  have hp : List.Perm ((ReverseSigned x).map Prod.fst) (x.map Prod.fst) := by
    simp [ReverseSigned, Function.comp_def]
  constructor
  · have hn := h.1
    simp only [List.map_append] at hn ⊢
    exact ((hp.append_left _).append_right _).symm.nodup hn
  · simpa [ReverseSigned] using h.2

/-- A reversal of a nonempty linear segment is a move on the circular representatives. -/
theorem signed_segment {M : ℕ} (g h : Genome M) (p x s : List (Signed M))
    (hex : x ≠ []) (hg : g.val = p ++ x ++ s)
    (hh : h.val = p ++ ReverseSigned x ++ s) : Inversion g h := by
  have hvg : WordOK (p ++ (x ++ s)) := by rw [← List.append_assoc, ← hg]; exact g.property
  have hvh : WordOK (p ++ (ReverseSigned x ++ s)) := by
    rw [← List.append_assoc, ← hh]; exact h.property
  let w : Genome M := ⟨_, rotation_ok _ _ hvg⟩
  let z : Genome M := ⟨_, rotation_ok _ _ hvh⟩
  have hw : w.val = x ++ (s ++ p) := List.append_assoc x s p
  have hz : z.val = ReverseSigned x ++ (s ++ p) := List.append_assoc _ _ _
  refine ⟨w, z, x.length, circular_rotate _ _ p (x ++ s) (by rw [hg, List.append_assoc]) rfl,
    List.length_pos_iff.mpr hex, ?_, ?_, ?_⟩
  · have hlen := w.property.2
    simp only [hw, List.length_append] at hlen
    omega
  · rw [hw, hz, List.take_left, List.drop_left]
  · exact circular_rotate _ _ (ReverseSigned x ++ s) p rfl (by rw [hh, List.append_assoc])

private theorem unsigned_tail {M : ℕ} (g h : Genome M) (p x y : List (Signed M))
    (hg : g.val = p ++ x) (hh : h.val = p ++ y) :
    List.Perm (x.map Prod.fst) (y.map Prod.fst) := by
  have hp := unsigned_perm g h
  rwa [hg, hh, List.map_append, List.map_append, List.perm_append_left_iff] at hp

/-- Every two valid signed orders are related by a finite walk of inversions. -/
theorem inversion_reachable {M : ℕ} (g h : Genome M) : ∃ d, InversionWalk g h d := by
  suffices ∀ (y p x : List (Signed M)) (g : Genome M),
      h.val = p ++ y → g.val = p ++ x → ∃ d, InversionWalk g h d from
    this h.val [] g.val g rfl rfl
  intro y
  induction y with
  | nil =>
    intro p x g hh hg
    have hp := (unsigned_tail g h p x [] hg hh).eq_nil
    simp only [List.map_eq_nil_iff] at hp
    have hgh : g = h := Subtype.ext (by rw [hh, hg, hp])
    subst g
    exact ⟨0, .zero (circular_refl h)⟩
  | cons a t ih =>
    intro p x g hh hg
    have hp := unsigned_tail g h p x (a :: t) hg hh
    have hmem : a.1 ∈ x.map Prod.fst := hp.mem_iff.mpr (by simp)
    obtain ⟨c, hc, hca⟩ := List.mem_map.mp hmem
    obtain ⟨l, r, he⟩ := List.mem_iff_append.mp hc
    have hw : g.val = p ++ (l ++ [c]) ++ r := by simp [hg, he]
    let z : Genome M :=
      ⟨_, reversed_valid p (l ++ [c]) r (by rw [← hw]; exact g.property)⟩
    have hi := signed_segment g z p (l ++ [c]) r (by simp) hw rfl
    let b := (c.1, !c.2)
    let s := ReverseSigned l ++ r
    have hz : z.val = p ++ b :: s := by simp [z, b, s, ReverseSigned]
    have hrest (w : Genome M) (hw : w.val = p ++ a :: s) : ∃ d, InversionWalk w h d := by
      exact ih (p ++ [a]) s w (by simp [hh]) (by simp [hw])
    have hh' : ∃ d, InversionWalk z h d := by
      by_cases heq : b = a
      · exact hrest z (by rw [hz, heq])
      have hflip : ReverseSigned [b] = [a] := by
        obtain ⟨u, s'⟩ := c
        obtain ⟨v, t'⟩ := a
        simp only at hca
        subst v
        cases s' <;> cases t' <;> simp_all [b, ReverseSigned]
      have hw' : z.val = p ++ [b] ++ s := by simp [hz]
      let w : Genome M := ⟨_, reversed_valid p [b] s (by rw [← hw']; exact z.property)⟩
      obtain ⟨d, hd⟩ := hrest w (by simp [w, hflip])
      exact ⟨d+1, .step (signed_segment _ _ p [b] s (by simp) hw' rfl) hd⟩
    obtain ⟨d, hd⟩ := hh'
    exact ⟨d+1, .step hi hd⟩

theorem shortest_walk {M : ℕ} (g h : Genome M) : InversionWalk g h (IDistance g h) :=
  Nat.sInf_mem (s := {d | InversionWalk g h d}) (inversion_reachable g h)

end LongEdgeParsimonyProof
