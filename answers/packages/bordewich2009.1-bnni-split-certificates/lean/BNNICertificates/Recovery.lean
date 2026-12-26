module
public import BNNICertificates.Evidence
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem descent_from_table (d : ℕ) (test : Table d)
    (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost d n T W) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ) :
    ∃ V, neighbor n W V ∧ μ / 6 - δ ≤ gain n W V D := by
  obtain ⟨k,le,P,a,b,ne,dis⟩ := disagreement n d T W hT hW hne hw
  obtain ⟨l,_,w⟩ := checkedSmallCertificate d k test _ _ le
    (P.size hT b).1 (P.size hW a).1 ne dis
  obtain ⟨R,hR,win⟩ := certificate_move _ _ _ _ _ _ w hm.le (ℓ ∘ P.expand)
    (fun s hs => hl _ (P.mem_view.mp hs).2)
  have r := w.2.1 _ hR
  have v := P.lift_move hW a r
  refine ⟨_,v,?_⟩
  rw [← P.exact_lift hW a r hT b ℓ p] at win
  have rev : close n (trueDistance T ℓ p) D δ := by
    intro i hi j hj lt
    rw [abs_sub_comm]
    exact herr i hi j hj lt
  linarith [v.stable rev]

theorem recovery_from_table (d : ℕ) (test : Table d)
    (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost d n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6)
    (path : Relation.ReflTransGen (step n D) W V) (stop : terminal n D V) :
    V = T := by
  have inv : binary n V ∧ widthAtMost d n T V := by
    clear stop
    induction path with
    | refl => exact ⟨hW,hw⟩
    | tail _ e ih =>
      have keep := preserveSplit _ _ _ _ _ _ _ _ _ hT hm hl herr (by linarith) e
      exact ⟨e.1.2.1,refine_width hT ih.1 e.1.2.1 ih.2 keep⟩
  by_contra ne
  obtain ⟨U,v,u⟩ := descent_from_table d test _ _ _ _ _ _ _ _ hT inv.1 ne inv.2 hm hl herr
  exact stop U ⟨v,sub_pos.mp ((sub_pos.mpr hδ).trans_le u)⟩

theorem universal_equivalence :
    (∀ n T W, binary n T → binary n W → ∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∀ p : ℕ → ℝ, terminal n (trueDistance T ℓ p) W → W = T) ↔
    (∀ n T W, binary n T → binary n W → W ≠ T → Disjoint W T →
      ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m) := by
  constructor
  · intro recov n T W hT hW ne _
    apply (pairAlternative n T W hT hW).mp
    intro ℓ pos
    by_contra! no
    exact ne (recov n T W hT hW ℓ pos _ no)
  intro cert n T W hT hW ℓ pos p stop
  by_contra h
  obtain ⟨k,_,P,a,b,ne,dis⟩ := disagreement n n T W hT hW h (any_width _ _ _ hT hW)
  have u := (P.size hT b).1
  have v := (P.size hW a).1
  obtain ⟨R,r,lt⟩ := (pairAlternative _ _ _ u v).mpr (cert _ _ _ u v ne dis)
    (ℓ ∘ P.expand) (fun _ hs => pos _ (P.mem_view.mp hs).2)
  have step' := P.lift_move hW a r
  apply stop (P.fill W R)
  refine ⟨step',sub_pos.mp ?_⟩
  change 0 < gain _ _ _ _
  rw [P.exact_lift hW a r hT b]
  exact sub_pos.mpr lt

end BNNICertificates
