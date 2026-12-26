module
public import OrderlySplits.Margin
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

def comparisons (F : System α) : Matrix (α × α × α) F ℝ :=
  Matrix.of fun p i => cut i.val p.1 p.2.2 - cut i.val p.1 p.2.1

omit [Fintype α] in
theorem comparisons_at (F : System α) (w : Finset α → ℝ) (x u v : α) :
    (comparisons F *ᵥ fun i => w i.val) (x,u,v) = weighted F w x v - weighted F w x u := by
  simp only [Matrix.mulVec,dotProduct,comparisons,Matrix.of_apply,sub_mul,
    mul_comm (cut _ _ _) (w _),sum_sub_distrib]
  rw [weighted,weighted,← sum_attach F (fun S => w S * cut S x v),
    ← sum_attach F (fun S => w S * cut S x u)]
  rfl

theorem rank_witness (F : System α) (pos : 0 < F.card)
    (w : Finset α → ℝ) (n : ∀ A ∈ F, 0 ≤ w A) :
    ∃ u : Finset α → ℕ, (∀ A ∈ F, u A ^ 2 ≤ F.card ^ F.card) ∧
      ∀ x y, strictSide (weighted F w) x y =
        strictSide (weighted F (fun A => (u A : ℝ))) x y := by
  have a : ∀ p i, Tiny (comparisons F p i) := by
    rintro ⟨x,y,z⟩ i
    simp only [comparisons,Matrix.of_apply,Tiny,cut]
    split_ifs <;> norm_num
  obtain ⟨k,b,g⟩ := integer_signs (comparisons F) a (fun i => w i.val)
    (fun i => n _ i.property) (by rwa [Fintype.card_coe])
  let u : Finset α → ℕ := fun S => if h : S ∈ F then k ⟨S,h⟩ else 0
  have e (i : F) : u i.val = k i := by simp [u,i.property]
  let v := fun S => (u S : ℝ)
  have d : (fun i : F => (k i : ℝ)) = fun i => v i.val := by funext i;rw [← e]
  rw [d] at g
  refine ⟨u,?_,?_⟩
  · intro S s
    simpa only [Fintype.card_coe] using
      (show u (⟨S,s⟩ : F).val ^ 2 ≤ Fintype.card F ^ Fintype.card F by rw [e];exact b _)
  intro y z
  ext x
  simp only [strictSide,mem_filter,mem_univ,true_and]
  have j := (g (x,y,z)).2
  have l := (g (x,z,y)).1
  rw [comparisons_at,comparisons_at,sub_pos,sub_pos] at j
  rw [comparisons_at,comparisons_at,sub_nonneg,sub_nonneg] at l
  exact ⟨j,fun t => lt_of_not_ge (fun m => t.not_ge (l m))⟩

theorem bounded_witness (F : System α) (pos : 0 < F.card) :
    ¬orderly F ↔ ∃ w : Finset α → ℕ, (∀ A ∈ F, w A ^ 2 ≤ F.card ^ F.card) ∧
      ¬inCone F (delta (weighted F (fun A => (w A : ℝ)))) := by
  constructor
  · intro h
    unfold orderly at h
    push Not at h
    obtain ⟨D,⟨w,n,rfl⟩,k⟩ := h
    obtain ⟨u,b,e⟩ := rank_witness F pos w n
    have d : delta (weighted F w) = delta (weighted F (fun A => (u A : ℝ))) := by
      funext x y
      simp only [delta,e]
    exact ⟨u,b,d ▸ k⟩
  rintro ⟨w,_,n⟩ o
  exact n (o _ ⟨_,fun _ _ => by positivity,rfl⟩)

end OrderlySplits
