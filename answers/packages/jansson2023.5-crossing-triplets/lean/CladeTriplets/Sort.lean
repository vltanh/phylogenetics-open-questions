module
public import CladeTriplets.Stops
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

abbrev Score (n : ℕ) := Fin n → Fin n → Fin n → ℚ

def volume (f : Score n) : ℚ := ∑ a, ∑ b, ∑ c, f a b c

def Distinct (a b c : Fin n) := a ≠ b ∧ a ≠ c ∧ b ≠ c

def ordered (f : Score n) : Score n := fun a b c =>
  if a < b ∧ b < c then f a b c else 0

theorem perm12 (f : Score n) : volume (fun a b c => f b a c) = volume f := by
  unfold volume;rw [sum_comm]

theorem perm23 (f : Score n) : volume (fun a b c => f a c b) = volume f := by
  apply sum_congr rfl
  intro a _;rw [sum_comm]

theorem volume_add (f g : Score n) :
    volume (fun a b c => f a b c + g a b c) = volume f + volume g := by
  simp only [volume,sum_add_distrib]

def sym (f : Score n) : Score n := fun a b c =>
  f a b c + f a c b + f b a c + f b c a + f c a b + f c b a

theorem volume_sort (f : Score n) (z : ∀ a b c, ¬Distinct a b c → f a b c = 0) :
    volume f = volume (ordered (sym f)) := by
  have w (g : Score n) :
      volume (fun a b c => if b < a ∧ a < c then g a b c else 0) =
      volume (ordered fun a b c => g b a c) := perm12 (ordered fun a b c => g b a c)
  let h := fun (a b c : Fin n) (v : ℚ) => if a < b ∧ b < c then v else 0
  have e : f = (fun a b c =>
      h a b c (f a b c) + h a c b (f a b c) + h b a c (f a b c) +
      h b c a (f a b c) + h c a b (f a b c) + h c b a (f a b c)) := by
    funext a b c
    unfold h
    have := z a b c
    unfold Distinct at this
    grind
  have t : ordered (sym f) = (fun a b c =>
      ordered f a b c + ordered (fun a b c => f a c b) a b c +
      ordered (fun a b c => f b a c) a b c + ordered (fun a b c => f c a b) a b c +
      ordered (fun a b c => f b c a) a b c + ordered (fun a b c => f c b a) a b c) := by
    funext a b c;simp only [ordered,sym];split <;> ring
  rw [t]
  conv_lhs => rw [e]
  simp only [volume_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (perm23 (ordered fun a b c => f a c b)))
    (w f)) ?_) ?_) ?_
  · exact (perm12 (fun a b c => ordered (fun a b c => f c a b) a c b)).trans
      (perm23 (ordered fun a b c => f c a b))
  · exact (perm23 (fun a b c => ordered (fun a b c => f b c a) b a c)).trans
      (perm12 (ordered fun a b c => f b c a))
  exact (perm12 (fun a b c => ordered (fun a b c => f c b a) c a b)).trans
    ((perm23 (fun a b c => ordered (fun a b c => f c b a) b a c)).trans
      (perm12 (ordered fun a b c => f c b a)))

end CladeTriplets
