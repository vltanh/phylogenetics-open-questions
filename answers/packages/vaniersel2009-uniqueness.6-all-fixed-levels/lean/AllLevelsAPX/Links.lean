module

public import AllLevelsAPX.Blocks

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

theorem indexed_filter (L : List (ℕ × ℕ)) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    (L.filter (fun a => decide (p a))).length =
      ∑ i ∈ range L.length, if p (arcAt L i) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, sum_range_succ', List.filter_cons]
    have go (i : ℕ) : arcAt (a :: L) (i+1) = arcAt L i := by simp [arcAt]
    have start : arcAt (a :: L) 0 = a := by simp [arcAt]
    by_cases ha : p a <;> simp [start, go, ha, ih]

theorem incident_card (L : List (ℕ × ℕ)) (t : ℕ) :
    #{i ∈ range L.length | (arcAt L i).1 = t ∨ (arcAt L i).2 = t} = incident L t := by
  unfold incident
  rw [indexed_filter]
  simp [sum_boole]

def torus (l x y : ℕ) : ℕ := (x%l)*l+y%l

def shear (l : ℕ) (row : Bool) (s i : ℕ) :=
  let a := i/l
  let b := i%l
  if row then torus l (a+2*b+s) b else torus l a (b+2*a+s)

theorem torus_components {l x y : ℕ} (hl : 0 < l) :
    torus l x y / l = x%l ∧ torus l x y % l = y%l := by
  unfold torus
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mul_comm, Nat.add_mul_div_left _ _ hl,
    Nat.div_eq_of_lt (Nat.mod_lt _ hl), Nat.mod_mod]
  simp

theorem shear_injective (l : ℕ) (hl : 0 < l) (row : Bool) (s : ℕ) :
    Set.InjOn (shear l row s) (↑(range (l^2)) : Set ℕ) := by
  intro i hi j hj eq
  simp only [mem_coe, mem_range, pow_two] at hi hj
  have ai := Nat.div_lt_of_lt_mul hi
  have aj := Nat.div_lt_of_lt_mul hj
  have bi := Nat.mod_lt i hl
  have bj := Nat.mod_lt j hl
  have hf := congrArg (· / l) eq
  have hs := congrArg (· % l) eq
  have uniq (ha : i/l = j/l) (hb : i%l = j%l) : i = j := by
    have := Nat.mod_add_div i l
    rw [ha, hb] at this
    exact this.symm.trans (Nat.mod_add_div j l)
  cases row
  · simp only [shear, Bool.false_eq_true, ite_false, (torus_components hl).1,
      (torus_components hl).2, Nat.mod_eq_of_lt ai, Nat.mod_eq_of_lt aj] at hf hs
    apply uniq hf
    rw [hf] at hs
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hs)).eq_of_lt_of_lt bi bj
  · simp only [shear, ite_true, (torus_components hl).1, (torus_components hl).2,
      Nat.mod_mod] at hf hs
    apply (uniq · hs)
    rw [hs] at hf
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hf)).eq_of_lt_of_lt ai aj

def stepLinks (l u : ℕ) : List (ℕ × ℕ) :=
  [(u, shear l true 0 u), (u, shear l true 1 u),
    (u, shear l false 0 u), (u, shear l false 1 u)].filter (fun e => decide (e.1 ≠ e.2))

theorem links_eq (m : ℕ) : links m =
    (List.range ((sideLength m)^2)).flatMap (stepLinks (sideLength m)) := rfl

theorem flat_incident (f : ℕ → List (ℕ × ℕ)) (t n : ℕ) :
    incident ((List.range n).flatMap f) t = ∑ i ∈ range n, incident (f i) t := by
  induction n with
  | zero => simp [incident]
  | succ n ih =>
    rw [sum_range_succ, List.range_succ, List.flatMap_append, ← ih]
    simp [incident]

theorem shear_column (l t : ℕ) (hl : 0 < l) (row : Bool) (s : ℕ) :
    (∑ i ∈ range (l^2), if shear l row s i = t then 1 else 0) ≤ 1 := by
  simp only [sum_boole, Nat.cast_id]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ui, ei⟩ := mem_filter.mp hi
  obtain ⟨uj, ej⟩ := mem_filter.mp hj
  exact shear_injective l hl row s ui uj (ei.trans ej.symm)

theorem incident_cons (u v t : ℕ) (L : List (ℕ × ℕ)) :
    incident (((u,v) :: L).filter (fun e => decide (e.1 ≠ e.2))) t ≤
      (if u = t then 1 else 0) + (if v = t then 1 else 0) +
      incident (L.filter (fun e => decide (e.1 ≠ e.2))) t := by
  unfold incident
  rw [List.filter_cons]
  simp only [decide_eq_true_eq]
  split
  · rw [List.filter_cons]
    simp only [decide_eq_true_eq]
    by_cases hu : u = t <;> by_cases hv : v = t <;> simp [hu, hv]
  · omega

theorem step_bound (l u t : ℕ) :
    incident (stepLinks l u) t ≤ 4*(if u = t then 1 else 0) +
      (if shear l true 0 u = t then 1 else 0) + (if shear l true 1 u = t then 1 else 0) +
      (if shear l false 0 u = t then 1 else 0) + (if shear l false 1 u = t then 1 else 0) := by
  let a := shear l true 0 u
  let b := shear l true 1 u
  let c := shear l false 0 u
  let d := shear l false 1 u
  have h₁ := incident_cons u a t [(u,b), (u,c), (u,d)]
  have h₂ := incident_cons u b t [(u,c), (u,d)]
  have h₃ := incident_cons u c t [(u,d)]
  have h₄ := incident_cons u d t []
  have h₅ : incident ([].filter (fun e : ℕ × ℕ => decide (e.1 ≠ e.2))) t = 0 := rfl
  unfold stepLinks
  dsimp only [a, b, c, d] at h₁ h₂ h₃ h₄
  omega

theorem link_degree (m t : ℕ) : incident (links m) t ≤ 8 := by
  rw [links_eq, flat_incident]
  let l := sideLength m
  have hl : 0 < l := Nat.succ_pos _
  apply le_trans (sum_le_sum (fun i _ => step_bound l i t))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_ite_eq']
  have a := shear_column l t hl true 0
  have b := shear_column l t hl true 1
  have c := shear_column l t hl false 0
  have d := shear_column l t hl false 1
  dsimp only [l] at a b c d ⊢
  split <;> omega

theorem links_bound (m : ℕ) (pos : 0 < m) : (links m).length ≤ 16 * m := by
  rw [links_eq]
  have aux (n : ℕ) : ((List.range n).flatMap (stepLinks (sideLength m))).length ≤ 4*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have small : (stepLinks (sideLength m) n).length ≤ 4 := List.length_filter_le _ _
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      omega
  apply le_trans (aux _)
  unfold sideLength
  have h := Nat.sqrt_le (m-1)
  nlinarith [Nat.sub_add_cancel pos]

end AllLevelsAPX
