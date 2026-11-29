module

public import QuartetSharp

@[expose] public section

namespace QuartetSharp

open Finset

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [LinearOrder C]

/-- Each ordered distinct same-colour pair is one strict quartet vote. A mixed
pair carries one tie vote. The constructors distinguish the three kinds. -/
abbrev DistinctPair (A : Type*) := {p : A × A // p.1 ≠ p.2}
abbrev Request (A B : Type*) := (A × B) ⊕ (DistinctPair A ⊕ DistinctPair B)

def accepts (red : A → C) (blue : B → C) : Request A B → Prop
  | .inl (a,b) => red a = blue b
  | .inr (.inl p) => red p.val.1 < red p.val.2
  | .inr (.inr p) => blue p.val.1 < blue p.val.2

instance (red : A → C) (blue : B → C) (q : Request A B) : Decidable (accepts red blue q) := by
  rcases q with p | (p | p) <;> simp only [accepts] <;> infer_instance

def mark (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def fiberCount (f : A → C) (i : C) : ℤ := ∑ a, mark (f a = i)
def tieCount (f : A → C) (g : B → C) : ℤ := ∑ a, ∑ b, mark (f a = g b)
def strictCount (f : A → C) : ℤ := ∑ a, ∑ b, mark (f a < f b)

/-- Exactly one summand for each requested oriented vote; diagonal strict
entries vanish. Multiplicities follow the generated requests above. -/
def agreementScore (red : A → C) (blue : B → C) : ℤ :=
  tieCount red blue + strictCount red + strictCount blue

theorem fiber_total (f : A → C) : (∑ i, fiberCount f i) = Fintype.card A := by
  simp only [fiberCount]
  rw [sum_comm]
  simp [mark]

theorem ties_by_class (f : A → C) (g : B → C) :
    tieCount f g = ∑ i, fiberCount f i * fiberCount g i := by
  unfold tieCount fiberCount
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i a => ∑ b, mark (f a = i) * mark (g b = i))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (f := fun i b => mark (f a = i) * mark (g b = i))]
  apply Finset.sum_congr rfl
  intro b _
  by_cases eq : f a = g b <;> simp [mark,eq,eq_comm]

omit [Fintype C] in
theorem strict_trichotomy (f : A → C) :
    2*strictCount f + tieCount f f = (Fintype.card A : ℤ)^2 := by
  have localId (a b : A) : mark (f a < f b) + mark (f b < f a) + mark (f a = f b) = 1 := by
    rcases lt_trichotomy (f a) (f b) with h|h|h
    · simp [mark,h,h.ne,not_lt_of_gt h]
    · simp [mark,h]
    · simp [mark,h,h.ne',not_lt_of_gt h]
  have ht := Finset.sum_congr (s₁ := (univ : Finset A)) rfl
    (fun a _ => Finset.sum_congr (s₁ := (univ : Finset A)) rfl (fun b _ => localId a b))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ht
  rw [Finset.sum_comm (f := fun a b => mark (f b < f a))] at ht
  dsimp [strictCount,tieCount]
  linarith [ht]

def diagonalEquiv (A : Type*) : {p : A × A // p.1 = p.2} ≃ A where
  toFun p := p.val.1
  invFun a := ⟨(a,a),rfl⟩
  left_inv := by rintro ⟨⟨a,b⟩,h⟩; change a = b at h; subst b; rfl
  right_inv _ := rfl

theorem pair_card (A : Type*) [Fintype A] [DecidableEq A] :
    Fintype.card (DistinctPair A) = (Fintype.card A)^2 - Fintype.card A := by
  rw [show Fintype.card (DistinctPair A) =
    Fintype.card (A × A) - Fintype.card {p : A × A // p.1 = p.2} from
    Fintype.card_subtype_compl (fun p : A × A => p.1=p.2)]
  rw [Fintype.card_congr (diagonalEquiv A), Fintype.card_prod,pow_two]

theorem request_card (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Fintype.card (Request A B) = Fintype.card A * Fintype.card B +
      ((Fintype.card A)^2-Fintype.card A) + ((Fintype.card B)^2-Fintype.card B) := by
  unfold Request
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,pair_card A,pair_card B,add_assoc]

omit [Fintype C] in
theorem strict_on_distinct [DecidableEq A] (f : A → C) :
    (∑ q : DistinctPair A, mark (f q.val.1 < f q.val.2)) = strictCount f := by
  let value (p : A × A) := mark (f p.1 < f p.2)
  have h := Fintype.sum_subtype_add_sum_subtype (fun p : A × A => p.1 ≠ p.2) value
  have zero (q : {p : A × A // ¬p.1 ≠ p.2}) : value q.val = 0 := by
    have eq : q.val.1=q.val.2 := Classical.not_not.mp q.property
    simp [value,eq,mark]
  simp_rw [zero] at h
  simpa [value,strictCount,Fintype.sum_prod_type] using h

omit [Fintype C] in
/-- The displayed score really counts the accepted members of the vote universe. -/
theorem score_requests [DecidableEq A] [DecidableEq B] (red : A → C) (blue : B → C) :
    (∑ q : Request A B, mark (accepts red blue q)) = agreementScore red blue := by
  change (∑ q : (A × B) ⊕ (DistinctPair A ⊕ DistinctPair B), mark (accepts red blue q)) = _
  simp only [Fintype.sum_sum_type,accepts,Fintype.sum_prod_type,strict_on_distinct]
  simp [agreementScore,tieCount,add_assoc]

theorem agreement_identity (red : A → C) (blue : B → C) :
    2 * agreementScore red blue = (Fintype.card A : ℤ)^2 + (Fintype.card B : ℤ)^2 -
      ∑ i, (fiberCount red i - fiberCount blue i)^2 := by
  have rr := strict_trichotomy red
  have bb := strict_trichotomy blue
  rw [ties_by_class] at rr bb
  have summand (i : C) : (fiberCount red i - fiberCount blue i)^2 =
      fiberCount red i * fiberCount red i + fiberCount blue i * fiberCount blue i -
      2*(fiberCount red i * fiberCount blue i) := by ring
  simp only [summand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold agreementScore
  rw [ties_by_class]
  linarith

theorem balanced_agreement {r : ℕ} (red blue : Fin r → C) :
    agreementScore red blue ≤ (r : ℤ)^2 := by
  have eq := agreement_identity red blue
  simp only [Fintype.card_fin] at eq
  have hn := Finset.sum_nonneg (s := (univ : Finset C))
    (fun i _ => sq_nonneg (fiberCount red i - fiberCount blue i))
  linarith

theorem constant_attains (r : ℕ) :
    agreementScore (fun _ : Fin r => (0 : Fin 1)) (fun _ : Fin r => (0 : Fin 1)) = (r : ℤ)^2 := by
  have eq := agreement_identity (fun _ : Fin r => (0 : Fin 1)) (fun _ : Fin r => (0 : Fin 1))
  simp only [sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    Finset.sum_const_zero,sub_zero,Fintype.card_fin] at eq
  linarith

end QuartetSharp
