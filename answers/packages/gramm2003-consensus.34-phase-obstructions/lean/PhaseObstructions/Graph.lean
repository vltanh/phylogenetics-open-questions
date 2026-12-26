module
public import PhaseObstructions.Edges
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

theorem graph_restriction {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) :
    fits rooted (graphMatrix v) E ↔ twoColourable E := by
  refine ⟨to_colour h,?_⟩
  rintro ⟨c,hc⟩
  let P : Phase (Fin v × Fin v) (v+1) := fun _ => Fin.lastCases (motive := fun _ => Bool) false c
  have hit (e : Fin v × Fin v) (x : Fin v) (b : Bool)
      (ho : allele (graphMatrix v) P e x.castSucc b = true) : inc x e := by
    by_contra hn
    have hh : graphMatrix v e x.castSucc = some false := by
      simpa [graphMatrix,inc,x.isLt.ne,Fin.val_inj] using hn
    simp [allele,hh] at ho
  refine ⟨P,?_⟩
  intro i j
  induction i using Fin.lastCases with
  | last => exact fun hij => (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast x =>
    induction j using Fin.lastCases with
    | last =>
      intro _
      refine ⟨(true,c x),?_⟩
      rintro (⟨_,he⟩|⟨e,_,ho⟩)
      · cases he
      have hx : inc x e := by
        obtain ⟨b,hb⟩ := ho
        exact hit e x b (congrArg Prod.fst hb)
      rw [diag_obs (at_vertex.mpr hx) (at_end e)] at ho
      simp [P] at ho
    | cast y =>
      intro hij
      refine ⟨(true,true),?_⟩
      rintro (⟨_,he⟩|⟨e,he,ho⟩)
      · cases he
      obtain ⟨hx,hy⟩ : inc x e ∧ inc y e := by
        obtain ⟨b,hb⟩ := ho
        exact ⟨hit e x b (congrArg Prod.fst hb),hit e y b (congrArg Prod.snd hb)⟩
      rw [diag_obs (at_vertex.mpr hx) (at_vertex.mpr hy)] at ho
      have hh := both (h e he) (Fin.castSucc_lt_castSucc_iff.mp hij) hx hy
      subst e
      exact hc _ he (by simpa [P] using ho)

theorem graph_repair {v : ℕ} (rooted : Bool) (E : Finset (Fin v × Fin v))
    (h : ∀ e ∈ E, e.1 < e.2) (k : ℕ) :
    (∃ D ⊆ E, Finset.card D ≤ k ∧ fits rooted (graphMatrix v) (E \ D)) ↔
      ∃ D ⊆ E, Finset.card D ≤ k ∧ twoColourable (E \ D) := by
  have hs (D : Finset (Fin v × Fin v)) :=
    graph_restriction rooted (E \ D) (fun e he => h e (mem_sdiff.mp he).1)
  simp_rw [hs]

end PhaseObstructions
