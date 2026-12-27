module

public import CircularValidation.Fit
public import CircularValidation.Stability

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {g h v' y' : Distance n}


lemma zero_in (n : ℕ) : circular (0 : Distance n) := by
  refine ⟨fun _ => 0,fun _ _ => le_rfl,?_⟩
  funext i j; simp [reconstruct]

lemma closed_all {X I : Type} [TopologicalSpace X] {P : X → I → Prop}
    (h : ∀ i, IsClosed {x : X | P x i}) : IsClosed {x : X | ∀ i, P x i} := by
  rw [show {x : X | ∀ i, P x i} = ⋂ i, {x : X | P x i} by ext; simp]
  exact isClosed_iInter h

lemma cone_closed (n : ℕ) : IsClosed {d : Distance n | circular d} := by
  have a : {d : Distance n | circular d} = {d | isDissimilarity d} ∩
      {d | ∀ p : ↥(chords n), 0 ≤ coefficient d p.val} := by
    ext f
    exact ⟨fun t => ⟨t.dis,fun p => (Proof.circular_coordinates _ t.dis).2.2.mp t _ p.property⟩,
      fun ⟨d,h⟩ => (Proof.circular_coordinates _ d).2.2.mpr fun p g => h ⟨p,g⟩⟩
  rw [a]
  apply IsClosed.inter
  · change IsClosed ({d : Distance n | ∀ i j, d i j = d j i} ∩ {d | ∀ i, d i i = 0})
    exact (closed_all (fun _ => closed_all (fun _ => isClosed_eq (by fun_prop) (by fun_prop)))).inter
      (closed_all (fun _ => isClosed_eq (by fun_prop) continuous_const))
  · exact closed_all (fun _ => isClosed_le continuous_const (by unfold coefficient;fun_prop))

lemma loss_nn (f d : Distance n) : 0 ≤ squareLoss f d :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma loss_cont (d : Distance n) : Continuous (fun f => squareLoss f d) := by
  unfold squareLoss;fun_prop

lemma entry_loss (p : x < y) (k : squareLoss f d ≤ η) :
    |f x y - d x y| ≤ Real.sqrt η := by
  refine Real.abs_le_sqrt ((single_le_sum (s := chords n)
    (f := fun p => (f p.1 p.2 - d p.1 p.2)^2) (fun _ _ => sq_nonneg _)
    (show (x,y) ∈ chords n from chord_iff.mpr p)).trans k)

lemma dis_loss (a : isDissimilarity f) (b : isDissimilarity d) (k : squareLoss f d ≤ η) :
    within (Real.sqrt η) f d := by
  intro i j
  rcases lt_trichotomy i j with p|rfl|p
  · exact entry_loss p k
  · simp [a.2,b.2]
  · rw [a.1 i j,b.1 i j]
    exact entry_loss p k

lemma within.add (a : within ε d f) (b : within η f o) : within (ε+η) d o := by
  intro i j
  exact (abs_sub_le _ _ _).trans (add_le_add (a i j) (b i j))

lemma small_level (h : isDissimilarity d) :
    IsCompact {f : Distance n | circular f ∧ squareLoss f d ≤ squareLoss 0 d} := by
  let r := Real.sqrt (squareLoss 0 d)
  apply (isCompact_closedBall d r).of_isClosed_subset
  · exact (cone_closed n).inter (isClosed_le (loss_cont d) continuous_const)
  · rintro f ⟨g,y⟩
    exact Metric.mem_closedBall.mpr (within_dist (dis_loss g.dis h y) (Real.sqrt_nonneg _))

/-- `thm:fit` Every dissimilarity has a least-squares fit in the nonnegative circular cone. -/
theorem Proof.fit_exists {n : ℕ} (d : Distance n) (h : isDissimilarity d) :
    ∃ f, fitting d f := by
  obtain ⟨f,⟨c,k⟩,t⟩ := (small_level h).exists_isMinOn
    ⟨0,zero_in n,le_rfl⟩ (loss_cont d).continuousOn
  refine ⟨f,c,fun v a => ?_⟩
  rcases le_total (squareLoss v d) (squareLoss 0 d) with g|g
  · exact t (show v ∈ {v | circular v ∧ squareLoss v d ≤ squareLoss 0 d} from ⟨a,g⟩)
  · exact k.trans g

end
end CircularValidation
