module

public import RepresentativeLadder.Fan
import all RepresentativeLadder.Network
import all RepresentativeLadder.Defs

namespace RepresentativeLadder

open Finset

variable {n : ℕ} {V : Type}

public theorem pair_bound {n : ℕ} {V : Type} [Fintype V] (G : Network V (Fin n))
    (hg : Normal G) :
    ∃ u v : Fin n, u ≠ v ∧ ∀ rows, netScore G rows + lost u v rows ≤ totalWeight rows := by
  classical
  obtain ⟨u,v,ne,h⟩ := missing_pair G hg
  refine ⟨u,v,ne,?_⟩
  intro rows
  induction rows with
  | nil => simp [netScore,lost,totalWeight]
  | cons t ts ih =>
    have bad (hp : samePair u v t.a t.b) : ¬shows G t.a t.b t.c := by
      rcases hp with ⟨a,b⟩|⟨a,b⟩
      · rw [a,b]; exact (h _).1
      · rw [a,b]; exact (h _).2
    simp only [netScore,lost,totalWeight,List.map_cons,List.sum_cons] at *
    split_ifs <;> grind only

public theorem fan_score {n : ℕ} (lab : Fin (n+2) ≃ Taxa n)
    (rows : List (WeightedTriple (n+2))) :
    netScore (fan lab) rows + lost (lab.symm (.inl false)) (lab.symm (.inl true)) rows =
      totalWeight rows := by
  classical
  induction rows with
  | nil => simp [netScore,lost,totalWeight]
  | cons t ts ih =>
    have e := fan_exact lab _ _ _ t.distinct.1 t.distinct.2.1 t.distinct.2.2
    simp only [netScore,lost,totalWeight,List.map_cons,List.sum_cons] at *
    split_ifs <;> grind only

public theorem pair_mass {n : ℕ} (rows : List (WeightedTriple n)) :
    (∑ u : Fin n, ∑ v : Fin n, lost u v rows) = 2 * totalWeight rows := by
  classical
  induction rows with
  | nil => simp [lost,totalWeight]
  | cons t ts ih =>
    have eq (u v : Fin n) :
        (if samePair u v t.a t.b then t.weight else 0) =
        (if t.a = u then if t.b = v then t.weight else 0 else 0) +
        (if t.b = u then if t.a = v then t.weight else 0 else 0) := by
      have ne := t.distinct.1
      unfold samePair
      split_ifs <;> grind only
    simp only [lost,totalWeight,List.map_cons,List.sum_cons,eq,sum_add_distrib] at *
    rw [ih]
    simp [sum_ite_irrel]
    omega

public theorem pair_minimum {n : ℕ} (rows : List (WeightedTriple (n+2))) :
    ∃ u v, u ≠ v ∧ ∀ x y, x ≠ y → lost u v rows ≤ lost x y rows := by
  classical
  let A := univ.filter fun p : Fin (n+2) × Fin (n+2) => p.1 ≠ p.2
  have a : A.Nonempty := ⟨(0,1),by simp [A]⟩
  obtain ⟨⟨u,v⟩,h,hm⟩ := exists_min_image A (fun p => lost p.1 p.2 rows) a
  exact ⟨u,v,(mem_filter.mp h).2,fun x y he => hm (x,y) (by simp [A,he])⟩

public theorem mean_bound {n : ℕ} (rows : List (WeightedTriple n)) (u v : Fin n)
    (hm : ∀ x y, x ≠ y → lost u v rows ≤ lost x y rows) :
    n * (n-1) * lost u v rows ≤ 2 * totalWeight rows := by
  classical
  rw [← pair_mass]
  have h (x : Fin n) : (n-1)*lost u v rows ≤ ∑ y, lost x y rows := by
    calc
      _ = ∑ _y ∈ univ.erase x, lost u v rows := by simp
      _ ≤ ∑ y ∈ univ.erase x, lost x y rows :=
        sum_le_sum fun y hy => hm x y (ne_of_mem_erase hy).symm
      _ ≤ _ := sum_le_sum_of_subset (erase_subset x univ)
  simpa [mul_assoc] using sum_le_sum (s := univ) (fun x _ => h x)

/-- Every minimizer of the close-pair weight yields an optimal network. -/
public theorem optimal_at {n : ℕ} (rows : List (WeightedTriple (n+2)))
    (u v : Fin (n+2)) (ne : u ≠ v)
    (hm : ∀ x y, x ≠ y → lost u v rows ≤ lost x y rows) :
    ∃ lab : Fin (n+2) ≃ Taxa n, Normal (fan lab) ∧
      netScore (fan lab) rows + lost u v rows = totalWeight rows ∧
      (∀ (V : Type) [Fintype V] (G : Network V (Fin (n+2))), Normal G →
        netScore G rows ≤ netScore (fan lab) rows) ∧
      ((n+2)*(n+1)-2)*totalWeight rows ≤ (n+2)*(n+1)*netScore (fan lab) rows := by
  obtain ⟨lab,ha,hb⟩ := choose_ports u v ne
  have hs := fan_score lab rows
  rw [ha,hb] at hs
  refine ⟨lab,fan_normal lab,hs,?_,?_⟩
  · intro V _ G hg
    obtain ⟨x,y,hxy,h⟩ := pair_bound G hg
    have := h rows
    have := hm x y hxy
    omega
  · have h : (n+2)*(n+1)*lost u v rows ≤ 2 * totalWeight rows := mean_bound rows u v hm
    rw [Nat.sub_mul, ← hs, mul_add]
    rw [← hs] at h
    omega

public theorem optimal_exists {n : ℕ} (rows : List (WeightedTriple (n+2))) :
    ∃ lab : Fin (n+2) ≃ Taxa n, Normal (fan lab) ∧
      ∀ (V : Type) [Fintype V] (G : Network V (Fin (n+2))), Normal G →
        netScore G rows ≤ netScore (fan lab) rows := by
  obtain ⟨u,v,h,h'⟩ := pair_minimum rows
  obtain ⟨lab,hg,_,opt,_⟩ := optimal_at rows u v h h'
  exact ⟨lab,hg,opt⟩

public theorem coverage_iff {n : ℕ} (rows : List (WeightedTriple (n+2))) :
    (∃ (V : Type) (_ : Fintype V) (G : Network V (Fin (n+2))),
      Normal G ∧ netScore G rows = totalWeight rows) ↔
    ∃ u v, u ≠ v ∧ lost u v rows = 0 := by
  constructor
  · rintro ⟨V,inst,G,hg,hs⟩
    obtain ⟨u,v,h,h'⟩ := pair_bound G hg
    have := h' rows
    exact ⟨u,v,h,by omega⟩
  · rintro ⟨u,v,ne,h⟩
    obtain ⟨lab,ha,hb⟩ := choose_ports u v ne
    have hs := fan_score lab rows
    rw [ha,hb,h,add_zero] at hs
    exact ⟨Fork n,inferInstance,fan lab,fan_normal lab,hs⟩

public theorem sharp_when_uniform {n : ℕ} (rows : List (WeightedTriple (n+2)))
    (mass : ℕ) (h : ∀ u v, u ≠ v → lost u v rows = mass) :
    ∃ lab : Fin (n+2) ≃ Taxa n, Normal (fan lab) ∧
      netScore (fan lab) rows + mass = totalWeight rows ∧
      ∀ (V : Type) [Fintype V] (G : Network V (Fin (n+2))), Normal G →
        netScore G rows + mass ≤ totalWeight rows := by
  obtain ⟨u,v,ne,hm⟩ := pair_minimum rows
  obtain ⟨lab,hg,hs,b,_⟩ := optimal_at rows u v ne hm
  rw [h u v ne] at hs
  refine ⟨lab,hg,hs,?_⟩
  intro V _ G g
  exact (Nat.add_le_add_right (b V G g) _).trans hs.le

end RepresentativeLadder
