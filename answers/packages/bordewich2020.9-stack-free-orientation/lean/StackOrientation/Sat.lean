module
public import StackOrientation.Design
@[expose] public noncomputable section
namespace StackOrientation

variable {C : Type} {σ : Equiv.Perm (Occ C)} {pos : Occ C → Bool} {N : ℕ}

theorem output_true (n : ℕ) (b t : Bool) :
    (output (ringAt n b) t).2 = false ↔ b = t := by
  cases b <;> cases t <;> simp [output,ringAt]

theorem route_complete (h : sat σ pos) (index : Pin C ≃ Fin N) :
    ∃ F R K, route σ pos N index (0,false) F R K := by
  obtain ⟨v,same,good⟩ := h
  let n := 3*N
  let R := fun i => ringAt n (v i)
  let out := fun j k => output (R (j,k)) (pos (j,k))
  let K := fun j => clauseAt (n+4) (out j 0) (out j 1)
  have bound (j k) : (out j k).1 ≤ n+4 := by
    unfold out R
    cases pos (j,k) <;> cases v (j,k) <;> simp [output,ringAt]
  have clause (j) : connect (K j) (out j 0) (out j 1) (out j 2) := by
    apply clause_valid _ _ _ _ (bound _ _) (bound _ _) (bound _ _)
    obtain ⟨i,e⟩ := good j
    have t : (out j i).2 = false := (output_true _ _ _).mpr e
    fin_cases i
    · exact .inl t
    · exact .inr (.inl t)
    exact .inr (.inr t)
  refine ⟨feeder,R,K,⟨by decide,?_⟩,?_,clause⟩
  · intro i
    apply feeder_valid
    have := i.isLt
    dsimp only [R,n]
    cases (index.symm i).2 <;> cases v (index.symm i).1 <;> simp [ringAt] <;> omega
  intro i
  have eq : v (σ.symm i) = v i := by simpa using same (σ.symm i)
  have con : (out i.1 i.2).2 = true → (K i.1 i.2.castSucc.castSucc).2 = false := by
    intro e
    apply clause_receives (clause i.1)
    rw [show ![out i.1 0,out i.1 1,out i.1 2] i.2 = out i.1 i.2 by
      generalize i.2 = k; fin_cases k <;> rfl]
    exact e
  have small (k : Fin N) : (feeder k.val 1).1 ≤ n := by
    have := k.isLt
    simp [n,feeder]
    omega
  unfold R
  rw [eq,←same i]
  exact ring_valid n (v i) (pos i) _ _ _ (clause_late _ _ _ _) con (small _) (small _) rfl rfl

theorem sat_iff [Fintype C] (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (N : ℕ)
    (index : Pin C ≃ Fin N) :
    sat σ pos ↔ ∃ F R K, route σ pos N index (0,false) F R K := by
  constructor
  · exact fun h => route_complete h index
  rintro ⟨F,R,K,g⟩
  exact route_sound g

end StackOrientation
