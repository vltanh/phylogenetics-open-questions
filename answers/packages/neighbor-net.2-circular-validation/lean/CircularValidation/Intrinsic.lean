module

public import CircularValidation.Cross

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {B : Fin n → Prop}


lemma aligned.eq (h : aligned B p) (t : Quartet n) : paired B t ↔ ll t p := by
  unfold paired ll side
  rcases h with h|h
  · simp only [h]
  · simp only [← h,not_not];tauto

lemma isolation_min (d : Distance n) (r : ℝ) (q : paired B t) (e : contrast d t = r)
    (y : ∀ s, paired B s → r ≤ contrast d s) : isolation d B = r := by
  apply IsLeast.csInf_eq
  refine ⟨⟨t,q,e⟩,?_⟩
  rintro _ ⟨s,k,rfl⟩
  exact y s k

lemma contrast_nn (d : Distance n) (t : Quartet n) : 0 ≤ contrast d t :=
  div_nonneg (le_max_left _ _) (by norm_num)

lemma contrast_ge (h : ∀ p ∈ chords n, 0 ≤ w p) (m : p ∈ chords n) (g : ll t p) :
    w p ≤ contrast (reconstruct w) t := by
  obtain ⟨a,b⟩ := total_diff w t
  have d := le_total_of h m g
  unfold contrast
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply le_max_of_le_right
  rcases some_alt t.a t.b t.c t.e with y|y|y
  · exact (no_side y p g).elim
  · have z : total w (mm t) = 0 := total_zero _ (no_side y)
    exact le_max_of_le_left (by linarith)
  · have z : total w (rr t) = 0 := total_zero _ (no_side y)
    exact le_max_of_le_right (by linarith)

lemma bound_contrast (h : circular d) (m : p ∈ chords n) :
    contrast d ⟨after p.1,p.2,after p.2,p.1⟩ = coefficient d p := by
  let t : Quartet n := ⟨after p.1,p.2,after p.2,p.1⟩
  have eq : diagonal d t - firstSum d t = 2 * coefficient d p := by
    simp only [diagonal,firstSum,t,coefficient]
    rw [h.dis.1 p.2 p.1,h.dis.1 (after p.2) p.1]; ring
  obtain ⟨w,k,rfl⟩ := h
  have g : total w (mm t) = 0 := total_zero _ (no_side (boundary_pattern m).2)
  obtain ⟨a,b⟩ := total_diff w t
  change contrast _ t = _
  unfold contrast
  rw [max_eq_left (by linarith [total_nn k (rr t)] :
      diagonal (reconstruct w) t - firstSum (reconstruct w) t ≥
      thirdSum (reconstruct w) t - firstSum (reconstruct w) t)]
  rw [max_eq_right (by linarith [total_nn k (ll t)]),eq];ring

lemma non_interval (b : properSide B)
    (h : ∀ p ∈ chords n, ¬ aligned B p) :
    ∃ t, paired B t ∧ alternate t.a t.b t.c t.e := by
  obtain ⟨⟨i,u⟩,⟨j,v⟩⟩ := b
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  let S := univ.filter (fun a => ¬(B a ↔ B z))
  have e (a) : a ∈ S ↔ ¬(B a ↔ B z) := by simp [S]
  have g : S.Nonempty := by
    by_cases t : B z
    · exact ⟨j,(e _).mpr (fun f => v (f.mpr t))⟩
    · exact ⟨i,(e _).mpr (fun f => t (f.mp u))⟩
  let a := S.min' g
  let c := S.max' g
  have t : a ∈ S := min'_mem _ _
  have y : c ∈ S := max'_mem _ _
  have m := (e a).mp t
  have r := (e c).mp y
  have p : 0 < a.val := Nat.pos_of_ne_zero (fun l => m (by rw [show a = z from Fin.ext l]))
  have k : a ≤ c := min'_le _ _ y
  have l : ∃ b, a ≤ b ∧ b ≤ c ∧ b ∉ S := by
    by_contra! f
    let x : Fin n := ⟨a.val-1,by omega⟩
    have d : x.val = a.val-1 := rfl
    have s (q) : inside (x,c) q ↔ q ∈ S := by
      change x < q ∧ q ≤ c ↔ _
      constructor
      · rintro ⟨j,g⟩;exact f _ (by omega) g
      · intro u
        have w : a ≤ q := min'_le _ _ u
        exact ⟨by omega,le_max' _ _ u⟩
    apply h (x,c) (chord_iff.mpr (show x < c from by omega))
    by_cases l : B z
    · right; intro q; rw [s,e];tauto
    · left; intro q; rw [s,e];tauto
  obtain ⟨b,z1,z2,z3⟩ := l
  rw [e] at z3
  refine ⟨⟨a,c,b,z⟩,?_,?_⟩
  · unfold paired side;dsimp;tauto
  · have r : z.val = 0 := rfl
    unfold alternate;dsimp;omega

/-- `thm:intrinsic` Circular distances give their weight to each represented split and zero to every omitted split. -/
theorem Proof.intrinsic_weight {n : ℕ} (d : Distance n) (h : circular d)
    (B : Fin n → Prop) (b : properSide B) :
    (∀ p ∈ chords n, aligned B p → isolation d B = coefficient d p) ∧
    ((∀ p ∈ chords n, ¬ aligned B p) → isolation d B = 0) := by
  constructor
  · intro p g y
    apply isolation_min _ _ ((y.eq _).mpr (boundary_pattern g).1) (bound_contrast h g)
    intro t z
    obtain ⟨w,u,rfl⟩ := h
    rw [coefficient_rec _ g]
    exact contrast_ge u g ((y.eq _).mp z)
  intro k
  obtain ⟨t,u,r⟩ := non_interval b k
  apply isolation_min _ _ u _ (fun _ _ => contrast_nn _ _)
  obtain ⟨w,j,rfl⟩ := h
  obtain ⟨l,p⟩ := total_diff w t
  have y : total w (ll t) = 0 := total_zero _ (no_side r)
  unfold contrast
  rw [max_eq_left (max_le (by linarith [total_nn j (mm t)]) (by linarith [total_nn j (rr t)]))]
  norm_num

end
end CircularValidation
