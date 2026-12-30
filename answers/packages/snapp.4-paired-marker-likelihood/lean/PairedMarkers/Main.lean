module

public import PairedMarkers.Defs

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

theorem state_count_bound (n : ℕ) (seen : Site → Bool) :
    Nat.card {x : Counts n // ∀ s, Permitted x s seen} ≤ (n + 1) ^ 8 := by
  classical
  have h : Fintype.card Kind = 8 := by decide
  have h' : Nat.card (Counts n) = (n+1)^8 := by
    simp [Counts, Nat.card_eq_fintype_card,h]
  rw [← h']
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem reversed_assignment_weights {V : Site → Type*}
    [∀ s, Fintype (V s)]
    (edges : (s : Site) → List (V s × V s))
    (obs : (s : Site) → V s → Option Bool)
    (seen : Site → Bool)
    (P : (s : Site) → V s × V s → Bool → Bool → ℝ)
    (hSym : ∀ s e a b, P s e a b = P s e b a) :
    letI := Classical.propDecidable
    (rootFactor seen * ∑ x : ((s : Site) → V s → Bool),
      (if ∀ s v b, obs s v = some b → x s v = b then
        ∏ s : Site, ((edges s).map fun e => P s e (x s e.1) (x s e.2)).prod
        else 0)) =
    rootFactor seen * ∑ x : ((s : Site) → V s → Bool),
      (if ∀ s v b, obs s v = some b → x s v = b then
        ∏ s : Site, ((edges s).map fun e => P s e (x s e.2) (x s e.1)).prod
        else 0) := by
  classical
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro x _
  split
  · apply prod_congr rfl
    intro s _
    apply congrArg List.prod
    apply List.map_congr_left
    exact fun e _ => hSym s e _ _
  rfl

theorem convolution {X : Type} [Fintype X] (l r : X → ℝ)
    (L R : X → X → ℝ) (J : X → X → Prop) [∀ a b, Decidable (J a b)] :
    (∑ a, ∑ b, if J a b then (∑ i, l i * L i a) * (∑ j, r j * R j b) else 0) =
    ∑ i, ∑ j, ∑ a, ∑ b, if J a b then l i * r j * L i a * R j b else 0 := by
  let f := fun a b i j => if J a b then l i * r j * L i a * R j b else 0
  have ex (a b) : (if J a b then (∑ i, l i * L i a) * (∑ j, r j * R j b) else 0) =
      ∑ i, ∑ j, f a b i j := by
    by_cases h : J a b
    · simp only [h,ite_true,f,sum_mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    simp [f,h]
  simp_rw [ex]
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := sum_congr rfl (fun a _ => sum_comm)
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
      sum_congr rfl (fun i _ => sum_congr rfl (fun a _ => sum_comm))
    _ = _ := sum_congr rfl (fun i _ => sum_comm)

private theorem convolution_instances {X : Type} [i : Fintype X] (j : Fintype X)
    (l r : X → ℝ) (L R : X → X → ℝ) (J : X → X → Prop) [∀ a b, Decidable (J a b)] :
    letI := i
    (∑ a, ∑ b, if J a b then (∑ i, l i * L i a) * (∑ j, r j * R j b) else 0) =
    letI := j
    ∑ i, ∑ j, ∑ a, ∑ b, if J a b then l i * r j * L i a * R j b else 0 := by
  have e : j = i := Subsingleton.elim _ _
  subst j
  exact convolution l r L R J

theorem joined_message {n : ℕ} (L R : Tree n) (bL bR : Branch) (z : Counts n) :
    letI := Classical.propDecidable
    message (.join L bL R bR) z =
      ∑ i : Counts n, ∑ j : Counts n, ∑ a : Counts n, ∑ b : Counts n,
        if IsJoin a b z then
          message L i * message R j * edgeKernel n bL i a * edgeKernel n bR j b
        else 0 := by
  classical
  rw [message]
  exact @convolution_instances (Counts n)
    (@Pi.instFintype Kind (fun _ => Fin (n+1)) instDecidableEqKind _ _)
    (@Pi.instFintype Kind (fun _ => Fin (n+1)) (fun a b => Classical.propDecidable (a = b)) _ _)
    (message L) (message R) (fun i a => edgeKernel n bL i a) (fun j b => edgeKernel n bR j b)
    (fun a b => IsJoin a b z) (fun a b => Classical.propDecidable _)

theorem two_chromosome_covariance_positive (c uA uB : ℝ)
    (hc : 0 < c) (huA : 0 < uA) (huB : 0 < uB) :
    0 < (c / (c + 4*uA + 4*uB) - c^2 / ((c + 4*uA)*(c + 4*uB))) / 4 := by
  have h : c / (c + 4*uA + 4*uB) - c^2 / ((c + 4*uA)*(c + 4*uB)) =
      (16*c*uA*uB)/((c + 4*uA + 4*uB)*(c + 4*uA)*(c + 4*uB)) := by
    field_simp
    ring
  rw [h]
  positivity

end PairedMarkers.Proof
