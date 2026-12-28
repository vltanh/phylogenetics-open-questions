module

public import TypeFourteen.Witness
public import TypeFourteen.MSC

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


open scoped Topology ContDiff
open Filter

lemma signal_analytic (a b c d : Fin 6) :
    ContDiff ℝ ⊤ (fun p : Coords ℝ => signal p a b c d) := by
  unfold signal contribution
  apply ContDiff.sum
  intro r _
  apply ContDiff.mul
  · apply contDiff_prod
    intro i _
    by_cases h : choice r i = true <;> simp [h] <;> fun_prop
  · apply ContDiff.sub contDiff_const
    apply contDiff_prod
    intro i _
    by_cases h : cut (choice r) a b c d i = true <;> simp [h] <;> fun_prop

lemma determinant_analytic (t : Assignment) :
    ContDiff ℝ ⊤ (fun p : Coords ℝ => testArea p t) := by
  have hs := signal_analytic
  simp only [testArea, testPoint]
  fun_prop

lemma wrong_dense (t : Assignment) (ht : t ∈ candidates) (h : t ≠ standard) :
    Dense {p : Coords ℝ | testArea p t ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hU'
  obtain ⟨p,hp⟩ := hU'
  by_contra e
  have heq : (fun q : Coords ℝ => testArea q t) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact by_contra fun hq' => e ⟨q,hq,hq'⟩
  exact outside_witness t ht h <|
    (determinant_analytic t).analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ p) heq (Set.mem_univ _)

theorem generic_roles :
    IsOpen {p | certified p} ∧ Dense {p | certified p} := by
  let S (t : Assignment) := {p : Coords ℝ | testArea p t ≠ 0}
  have ho (t : Assignment) : IsOpen (S t) :=
    isOpen_ne_fun (determinant_analytic t).continuous continuous_const
  suffices ∀ L : List Assignment, (∀ t ∈ L, t ∈ candidates) →
      IsOpen {p : Coords ℝ | ∀ t ∈ L, t ≠ standard → p ∈ S t} ∧
      Dense {p : Coords ℝ | ∀ t ∈ L, t ≠ standard → p ∈ S t} by
    exact this candidates (fun _ => id)
  intro L
  induction L with
  | nil => simp
  | cons t l ih =>
    intro ht
    obtain ⟨hopen,hd⟩ := ih fun a ha => ht a (List.mem_cons_of_mem _ ha)
    by_cases he : t = standard
    · simpa [he] using And.intro hopen hd
    simp only [List.forall_mem_cons, he, ne_eq, not_false_eq_true, true_implies,
      Set.ofPred_and]
    exact ⟨(ho t).inter hopen, (wrong_dense t (ht t (by simp)) he).inter_of_isOpen_left
      hd (ho t)⟩

theorem collinear (P : Spine) : area (probe P).L (probe P).R = 0 := by
  unfold area
  simp only [fun i => (triple_contrasts P i).1, fun i => (triple_contrasts P i).2]
  ring

end TypeFourteenProof
