module

public import ExtraTaxon.CellDefs
public import ExtraTaxon.Covariance

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S J : Type}

def partitionsEquiv {Y : Type} (e : X ≃ Y) : Setoid X ≃ Setoid Y where
  toFun := movePartition e
  invFun := movePartition e.symm
  left_inv P := by
    ext x y
    change P (e.symm (e x)) (e.symm (e y)) ↔ P x y
    simp
  right_inv P := by
    ext x y
    change P (e (e.symm x)) (e (e.symm y)) ↔ P x y
    simp

theorem touchard_eq (X : Type) [Fintype X] (z : ℝ) :
    touchard (Fintype.card X) z = ∑ P : Setoid X, z ^ Fintype.card (Quotient P) := by
  symm
  apply Fintype.sum_equiv (partitionsEquiv (Fintype.equivFin X))
  intro P
  exact congrArg (fun n : ℕ => z ^ n) (Fintype.card_congr (moveBlocks (Fintype.equivFin X) P))

theorem cell_surjective (f : X → J) (d : ∀ j, Setoid (fibers f j)) :
    Function.Surjective (blocksByCell f d) := by
  rintro ⟨j,B⟩
  refine Quotient.inductionOn B ?_
  rintro ⟨x,rfl⟩
  exact ⟨x,rfl⟩

theorem cell_mk (f : X → J) (d : ∀ j, Setoid (fibers f j)) (j : J) (x : fibers f j) :
    blocksByCell f d x.val = Sigma.mk j (Quotient.mk (d j) x) := by
  rcases x with ⟨x,rfl⟩
  rfl

def restrictCells (f : X → J) (P : Setoid X) (j : J) : Setoid (fibers f j) :=
  Setoid.comap Subtype.val P

theorem restrict_join (f : X → J) (d : ∀ j, Setoid (fibers f j)) :
    restrictCells f (Setoid.ker (blocksByCell f d)) = d := by
  funext j
  ext x y
  change blocksByCell f d x.val = blocksByCell f d y.val ↔ d j x y
  rw [cell_mk f d j x,cell_mk f d j y]
  exact ⟨fun h => Quotient.exact ((sigma_mk_injective (β := fun j => Quotient (d j))) h),
    fun h => congrArg (Sigma.mk j) (Quotient.sound h)⟩

theorem join_restrict (f : X → J) (P : Setoid X) (h : P ≤ Setoid.ker f) :
    Setoid.ker (blocksByCell f (restrictCells f P)) = P := by
  let d := restrictCells f P
  ext x y
  change blocksByCell f d x = blocksByCell f d y ↔ P x y
  have he (hx : f x = f y) : blocksByCell f d x = blocksByCell f d y ↔ P x y := by
    rw [cell_mk f d (f y) ⟨x,hx⟩,cell_mk f d (f y) ⟨y,rfl⟩]
    exact ⟨fun eq => Quotient.exact (s := d (f y)) ((sigma_mk_injective (β := fun j => Quotient (d j))) eq),
      fun eq => congrArg (Sigma.mk (f y)) (Quotient.sound (s := d (f y)) eq)⟩
  exact ⟨fun eq => (he (congrArg Sigma.fst eq)).mp eq, fun eq => (he (h eq)).mpr eq⟩

variable [Fintype X] [Fintype S]

theorem cell_weight (π : S → ℝ) (χ ψ : X → S)
    (d : ∀ p, Setoid (fibers (fun i => (χ i,ψ i)) p)) :
    let P := Setoid.ker (blocksByCell (fun i => (χ i,ψ i)) d)
    ∏ p : S × S, (π p.1 * π p.2) ^ Fintype.card (Quotient (d p)) =
      law π P χ * law π P ψ := by
  intro P
  let f i := (χ i,ψ i)
  let e := Setoid.quotientKerEquivOfSurjective (blocksByCell f d) (cell_surjective f d)
  have h₁ : law π P χ = ∏ B : Quotient P, π (e B).1.1 :=
    law_coloring π P (fun B => (e B).1.1)
  have h₂ : law π P ψ = ∏ B : Quotient P, π (e B).1.2 :=
    law_coloring π P (fun B => (e B).1.2)
  rw [h₁,h₂,← Finset.prod_mul_distrib]
  symm
  calc
    _ = ∏ b : Σ p, Quotient (d p), π b.1.1 * π b.1.2 :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.prod_sigma]; simp

/-- `lem:moment` The pattern Gram matrix factors into Touchard polynomials. -/
theorem moment_eq (π : S → ℝ) (χ ψ : X → S) :
    moment π χ ψ = ∑ P : Setoid X, law π P χ * law π P ψ := by
  let f i := (χ i,ψ i)
  have hc (p : S × S) : frequencyTable χ ψ p.1 p.2 = Fintype.card (fibers f p) := by
    rcases p with ⟨s,t⟩
    simp [frequencyTable,fibers,f]
  unfold moment
  simp_rw [hc,touchard_eq]
  rw [Fintype.prod_sum]
  apply Finset.sum_bij_ne_zero (fun d _ _ => Setoid.ker (blocksByCell f d))
  · exact fun _ _ _ => Finset.mem_univ _
  · intro d _ _ g _ _ he
    simpa only [restrict_join] using congrArg (restrictCells f) he
  · intro P _ hn
    have h : P ≤ Setoid.ker f := by
      have h₁ : P ≤ Setoid.ker χ := by
        by_contra h
        exact hn (by rw [law_vanish π P χ h,zero_mul])
      have h₂ : P ≤ Setoid.ker ψ := by
        by_contra h
        exact hn (by rw [law_vanish π P ψ h,mul_zero])
      exact fun _ _ eq => Prod.ext (h₁ eq) (h₂ eq)
    refine ⟨restrictCells f P,Finset.mem_univ _,?_,join_restrict f P h⟩
    rw [cell_weight π χ ψ (restrictCells f P)]
    simpa only [f,join_restrict (fun i => (χ i,ψ i)) P h] using hn
  · exact fun d _ _ => cell_weight π χ ψ d

end ExtraTaxon
