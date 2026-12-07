module
public import WeightedFit.Basic
@[expose] public section
namespace WeightedFit
open scoped BigOperators

/-- The elementary score lemma is included to connect the metric theorems to wQfit;
    it is not claimed as a new kernel identity. -/
lemma weightedFit_one_iff {Q : Type*} [finite : Fintype Q] [nonempty : Nonempty Q]
    (a b : Q → Fin 3) (u v : Q → ℝ)
    (hu : ∀ q, 0<u q) (hv : ∀ q, 0<v q) :
    weightedFit a b u v=1 ↔ ∀ q, a q=b q ∧ u q=v q := by
  classical
  let D := ∑ q, ((u q)^2+(v q)^2)
  let N := ∑ q, (if a q=b q then (2:ℝ) else -1)*u q*v q
  let E := fun q => (u q)^2+(v q)^2-(if a q=b q then (2:ℝ) else -1)*u q*v q
  have hE : ∀ q, 0≤E q := by
    intro q
    dsimp [E]
    split_ifs
    · nlinarith [sq_nonneg (u q-v q)]
    · nlinarith [mul_pos (hu q) (hv q),sq_nonneg (u q),sq_nonneg (v q)]
  have hD : 0<D := by
    let q₀ : Q := Classical.choice (inferInstance : Nonempty Q)
    have hle : (u q₀)^2+(v q₀)^2≤D := by
      exact Finset.single_le_sum (f := fun q => (u q)^2 + (v q)^2)
        (fun q _ => by positivity) (Finset.mem_univ q₀)
    have hpos : 0<(u q₀)^2+(v q₀)^2 := by
      have h := hu q₀
      positivity
    linarith
  constructor
  · intro h
    have hND : N=D := by
      have hh : N/D=1 := h
      have he := (div_eq_iff (ne_of_gt hD)).mp hh
      linarith
    have hsum : ∑ q, E q=0 := by
      dsimp [E]
      rw [Finset.sum_sub_distrib]
      change D-N=0
      linarith
    intro q
    have hle : E q≤∑ j, E j :=
      Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ q)
    have he : E q=0 := by rw [hsum] at hle; exact le_antisymm hle (hE q)
    by_cases hab : a q=b q
    · refine ⟨hab,?_⟩
      dsimp [E] at he
      simp [hab] at he
      have hz : (u q-v q)^2=0 := by nlinarith [he]
      have hd : u q-v q=0 := (sq_eq_zero_iff).mp hz
      linarith
    · dsimp [E] at he
      simp [hab] at he
      have hp := mul_pos (hu q) (hv q)
      nlinarith [sq_nonneg (u q),sq_nonneg (v q)]
  · intro h
    have hab : a=b := funext (fun q => (h q).1)
    have huv : u=v := funext (fun q => (h q).2)
    subst b
    subst v
    apply weightedFit_self
    have hd : D=∑ q, 2*(u q)^2 := by
      dsimp [D]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    rw [hd] at hD
    exact ne_of_gt hD

lemma balSame_iff {l m : Six} (hl : Positive l) (hm : Positive m) :
    balSame l m ↔ ∀ q, balWeight l q=balWeight m q := by
  constructor
  · intro h q
    exact (ratio_eq_iff _ _ _ _ (balI_pos hl q) (balP_pos hl q)
      (balI_pos hm q) (balP_pos hm q)).2 (h q)
  · intro h q
    exact (ratio_eq_iff _ _ _ _ (balI_pos hl q) (balP_pos hl q)
      (balI_pos hm q) (balP_pos hm q)).1 (h q)
lemma balWeight_pos {l : Six} (hl : Positive l) (q : Fin 15) : 0<balWeight l q := by
  unfold balWeight
  have hi := balI_pos hl q
  have hp := balP_pos hl q
  positivity
lemma catWeight_pos {l : Six} (hl : Positive l) (q : Fin 15) : 0<catWeight l q := by
  unfold catWeight
  have hi := catI_pos hl q
  have hp := catP_pos hl q
  positivity
lemma homothetic_balSame {l m : Six} (h : Homothetic l m) : balSame l m := by
  obtain ⟨r,hr,h⟩ := h
  intro q
  fin_cases q <;> simp [balI,balP,h] <;> ring
lemma homothetic_catSame {l m : Six} (h : Homothetic l m) : catSame l m := by
  obtain ⟨r,hr,h⟩ := h
  intro q
  fin_cases q <;> simp [catI,catP,h] <;> ring

end WeightedFit
