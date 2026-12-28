module
public import BNNICertificates.Depth
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

theorem block_sum (h : binary n F) (a : P.Refines F) (v : binary k H)
    (hi : i ∈ «universe» k) (hj : j ∈ «universe» k) (ne : i ≠ j) :
    ∑ x ∈ P.block i, ∑ y ∈ P.block j, change F (P.fill F H) x y =
      change (P.view F) H i j := by
  let f := mass (P.dirs F i)
  let g := mass (P.dirs F j)
  let d := change (P.view F) H i j
  have eq (x) (hx : x ∈ P.block i) (y) (hy : y ∈ P.block j) :
      change F (P.fill F H) x y = f x * g y * d := by
    have dirs_eq (r) (hr : r ∈ «universe» k) : P.dirs (P.fill F H) r = P.dirs F r := by
      rw [dirs,dirs,P.fringe_fill F v hr]
    unfold f g d change
    rw [P.cross_weight h a hi hj ne hx hy,
      P.cross_weight (P.fill_binary h a v) (P.fill_frame h v) hi hj ne hx hy,
      dirs_eq i hi,dirs_eq j hj,P.view_fill h v,mul_sub]
  have row (x) (hx : x ∈ P.block i) :
      ∑ y ∈ P.block j, change F (P.fill F H) x y = f x * d := by
    rw [sum_congr rfl (eq _ hx),← sum_mul,← mul_sum,show ∑ y ∈ P.block j, g y = 1 from
      P.measure h a hj,mul_one]
  rw [sum_congr rfl row,← sum_mul,show ∑ x ∈ P.block i, f x = 1 from P.measure h a hi,one_mul]

theorem gain_lift (h : binary n F) (a : P.Refines F) (v : binary k H)
    (hs : s ⊆ «universe» k) :
    gain n F (P.fill F H) (cut (P.expand s)) = gain k (P.view F) H (cut s) := by
  have dl : (↑s : Set _).PairwiseDisjoint P.block :=
    fun _ m _ b => P.separate _ (hs m) _ (hs b)
  have dr : (↑(«universe» k \ s) : Set _).PairwiseDisjoint P.block :=
    fun _ m _ b => P.separate _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp b).1
  rw [gain_cut _ _ (P.expand_sub hs),gain_cut _ _ hs,← P.out hs,expand,expand,sum_biUnion dl]
  apply sum_congr rfl
  intro i hi
  simp_rw [sum_biUnion dr]
  rw [sum_comm]
  exact sum_congr rfl fun j hj =>
    P.block_sum h a v (hs hi) (mem_sdiff.mp hj).1 (fun e => (mem_sdiff.mp hj).2 (e ▸ hi))

theorem external_bound {r : Side} (h : neighbor n F G) (w : Swap F G s t)
    (hu : r ⊆ «universe» n) (co : compatible r s) :
    gain n F G (cut r) ≤ 0 := by
  rcases co with u|u|u
  · exact h.cost hu fun _ hi _ hj => w.same (iff_of_true (u hi) (u hj))
  · have eq : gain n F G (cut r) = gain n F G (cut («universe» n \ r)) := by
      rw [gain_eq,gain_eq]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp [cut,hi,(mem_filter.mp hj).1,not_iff_not]
    rw [eq]
    exact h.cost sdiff_subset fun _ hi _ hj =>
      w.same (iff_of_false (mt (@u _) (mem_sdiff.mp hi).2) (mt (@u _) (mem_sdiff.mp hj).2))
  exact h.cost hu fun _ hi _ hj =>
    w.same (iff_of_false (disjoint_left.mp u hi) (disjoint_left.mp u hj))

theorem outside_zero {T : Topology} (h : binary n F) (a : P.Refines F)
    (v : neighbor k (P.view F) H) (u : binary n T) (hs : s ∈ P.fringeAll T) :
    gain n F (P.fill F H) (cut s) = 0 := by
  obtain ⟨x,y,w⟩ := v.swap
  have eq : P.fill F (P.view F) = F := P.split_frame a
  have sw : Swap F (P.fill F H) (P.expand x) (P.expand y) := by
    have e := P.lift_diff h v.1 v.2.1 w.1
    have d := P.lift_diff h v.2.1 v.1 w.2
    rw [eq] at e d
    exact ⟨e,d⟩
  have hi := P.lift_move h a v
  have rev : neighbor n (P.fill F H) F := ⟨hi.2.1,h,hi.2.2.2,hi.2.2.1⟩
  have sub := (u.2.2.1 _ (P.fringe_sub hs)).1
  have left := external_bound hi sw sub (P.separated u (v.1.2.2.1 _ w.removed.1) hs).2.flip
  have right := external_bound rev (show Swap _ _ (P.expand y) (P.expand x) from ⟨sw.2,sw.1⟩)
    sub (P.separated u (v.2.1.2.2.1 _ w.added.1) hs).2.flip
  unfold gain at *
  linarith

theorem exact_lift (h : binary n F) (a : P.Refines F) (v : neighbor k (P.view F) H)
    (u : binary n G) (b : P.Refines G) (ℓ : Side → ℝ) (p : ℕ → ℝ) :
    gain n F (P.fill F H) (trueDistance G ℓ p) =
      gain k (P.view F) H (trueDistance (P.view G) (ℓ ∘ P.expand) (fun _ => 0)) := by
  rw [(P.lift_move h a v).additive,exact_gain]
  have dis : Disjoint (P.inner G) (P.fringeAll G) := by
    apply disjoint_left.mpr
    intro t ht m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (P.separated u (P.mem_view.mp hx).1 m).1 rfl
  have eq := sum_union (f := fun s => ℓ s * gain n F (P.fill F H) (cut s)) dis
  rw [P.split_frame b] at eq
  rw [eq,sum_eq_zero (s := P.fringeAll G)
    (fun s hs => mul_eq_zero_of_right _ (P.outside_zero h a v u hs)),add_zero,inner]
  have inj : Set.InjOn P.expand ↑(P.view G) :=
    fun _ u _ z => P.inject (P.mem_view.mp u).1.1 (P.mem_view.mp z).1.1
  rw [sum_image inj]
  exact sum_congr rfl fun _ hs => congrArg (ℓ (P.expand _) * ·)
    (P.gain_lift h a v.2.1 (P.mem_view.mp hs).1.1)

end Ports
end BNNICertificates
