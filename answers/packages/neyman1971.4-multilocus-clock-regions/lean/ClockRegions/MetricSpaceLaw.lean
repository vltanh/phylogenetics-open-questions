module
public import ClockRegions.Problem
public import ClockRegions.Factor
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {Θ : Type} [PseudoMetricSpace Θ] {X : Type} [Fintype X]
variable {D : ℕ → Type} [∀ n, Fintype (D n)]

omit [PseudoMetricSpace Θ] in
theorem pool_family (M : Model Θ X) (S : Set Θ) (ne : S.Nonempty) :
    ∃ A : Family X, A.laws = closure (convexHull ℝ (pool M S)) := by
  have valid (p) (hp : p ∈ pool M S) : law p := by
    obtain ⟨a,_,h⟩ := hp
    exact M.valid a p h
  have sub : pool M S ⊆ Set.Icc (0:X → ℝ) 1 := by
    intro p hp
    refine ⟨(valid p hp).1,fun x => ?_⟩
    exact (single_le_sum (f := p) (fun i _ => (valid p hp).1 i) (mem_univ x)).trans
      (valid p hp).2.le
  have inc := closure_minimal (convexHull_min sub (convex_Icc (𝕜 := ℝ) _ _)) isClosed_Icc
  have hn : (pool M S).Nonempty := by
    obtain ⟨a,ha⟩ := ne
    obtain ⟨p,hp⟩ := M.attainable a
    exact ⟨p,a,ha,hp⟩
  refine ⟨⟨_, hn.convexHull.closure,
    isCompact_Icc.of_isClosed_subset isClosed_closure inc,
    (convex_convexHull ℝ (pool M S)).closure, fun p hp => ⟨(inc hp).1,?_⟩⟩,rfl⟩
  have pos := extend_expect _ (fun _ => 1) 1 (fun q h => by
    simpa [expect] using (valid q h).2.le) p hp
  have neg := extend_expect _ (fun _ => -1) (-1) (fun q h => by
    simp [expect,(valid q h).2]) p hp
  exact le_antisymm (by simpa [expect] using pos) (by simpa [expect] using neg)

theorem shrinking_necessary (M : ∀ n, Model Θ (D n)) (h : shrinking M) :
    distinguishable M := by
  rintro S T s t ⟨d,hd,apartST⟩ ε he
  filter_upwards [h (d/2) (by positivity) ((ε/2)^2) (by positivity)] with n hn
  obtain ⟨C,width,cov⟩ := hn
  obtain ⟨A,ha⟩ := pool_family (M n) S s
  obtain ⟨B,hb⟩ := pool_family (M n) T t
  let E := fun x => ∃ b ∈ T, b ∈ C x
  have err : errors A B ((ε/2)^2) E := by
    constructor
    · rw [ha]
      apply extend_event
      rintro p ⟨a,hs,hp⟩
      refine (monotone_mass _ ((M n).valid _ _ hp) _ _ ?_).trans (cov _ _ hp)
      rintro x ⟨b,ht,hb'⟩ hx
      linarith [width x a hx b hb', apartST a hs b ht]
    · rw [hb]
      apply extend_event
      rintro p ⟨b,ht,hp⟩
      exact (monotone_mass _ ((M n).valid _ _ hp) _ _ (fun _ hx h' =>
        hx ⟨b,ht,h'⟩)).trans (cov _ _ hp)
  have bound := necessary A B _ E err
  unfold AffBound at bound
  rw [ha,hb,Real.sqrt_sq (by positivity : 0 ≤ ε/2),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at bound
  exact bound


theorem metric_criterion (M : ∀ n, Model Θ (D n))
    (bounded : TotallyBounded (Set.univ : Set Θ)) :
    shrinking M ↔ distinguishable M := by
  refine ⟨shrinking_necessary M, ?_⟩
  intro sep δ hd ε he
  have pos : 0 < δ/8 := by positivity
  obtain ⟨t,ft,cover⟩ := Metric.totallyBounded_iff.mp bounded _ pos
  let _ : Fintype t := ft.fintype
  let _ : LinearOrder t := LinearOrder.lift' _ (Fintype.equivFin t).injective
  let S := fun i : t => Metric.ball (i.val) (δ/8)
  have hn (i : t) : (S i).Nonempty := ⟨_,Metric.mem_ball_self pos⟩
  choose A eq using fun n i => pool_family (M n) (S i) (hn i)
  let far := fun i j : t => δ/2 < dist i.val j.val
  have sym (i j : t) : far i j → far j i := by unfold far; rw [dist_comm]; exact id
  have irr (i : t) : ¬ far i i := by unfold far; rw [dist_self]; linarith
  have test : identifiable D A far := by
    intro r hr
    unfold apart
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases f : far i j
    · have gap : ∃ d : ℝ, 0 < d ∧ ∀ a ∈ S i, ∀ b ∈ S j, d ≤ dist a b := by
        refine ⟨δ/4,by positivity,?_⟩
        intro a ha b hb
        have x := Metric.mem_ball.mp ha
        have y := Metric.mem_ball.mp hb
        unfold far at f
        rw [dist_comm] at x
        linarith [dist_triangle4 i.val a b j.val]
      filter_upwards [sep _ _ (hn i) (hn j) gap r hr] with n bound
      intro _
      unfold AffBound
      rwa [eq,eq]
    exact Eventually.of_forall fun _ h => (f h).elim
  filter_upwards [(criterion D A far sym irr).mpr test ε he] with n good
  obtain ⟨keep,compat,omitBound⟩ := good
  refine ⟨fun x => {a | ∃ i, keep i x ∧ a ∈ S i},?_,?_⟩
  · have near (i j : t) (h : ¬ far i j) : ∀ a ∈ S i, ∀ b ∈ S j, dist a b ≤ δ := by
      intro a ha b hb
      have x := Metric.mem_ball.mp ha
      have y := Metric.mem_ball.mp hb
      unfold far at h
      rw [dist_comm] at y
      linarith [dist_triangle4 a i.val j.val b]
    exact fun x a ha b hb => diameter S far keep compat δ near x a b ha hb
  intro a p hp
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ a))
  obtain ⟨mem,h⟩ := Set.mem_iUnion.mp hy
  let i : t := ⟨y,mem⟩
  have inc : p ∈ (A n i).laws := by
    rw [eq]
    exact subset_closure (subset_convexHull ℝ _ ⟨a,h,hp⟩)
  exact (monotone_mass _ ((M n).valid _ _ hp) _ _
    (fun x hx ki => hx ⟨i,ki,h⟩)).trans (omitBound i p inc)

end ClockRegions
