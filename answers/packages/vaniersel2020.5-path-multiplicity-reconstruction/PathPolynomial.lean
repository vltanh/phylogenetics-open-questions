module
public import LocalVisits
@[expose] public section
namespace MultisetReconstruction
open NetworkDistances Polynomial
variable {V W : Type*}

theorem ledger_membership [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (p : List V) :
    p ∈ enumerate G (Fintype.card V) Finset.univ x y ↔ Route G x p y := by
  rw [enumerate_iff]
  refine ⟨fun h=>h.1,fun h=>⟨h,?_,by simp⟩⟩
  have bound := h.nodup.length_le_card
  simp only [List.length_cons] at bound
  omega

noncomputable instance pathFintype [Fintype V] (G : SimpleGraph V) (x y : V) : Fintype (Paths G x y) := by
  classical
  exact Fintype.ofFinset (p := {l | Route G x l y}) (enumerate G (Fintype.card V) Finset.univ x y) (ledger_membership G x y)

noncomputable def histogram [Fintype V] (G : SimpleGraph V) (x y : V) : Polynomial ℕ :=
  ∑ p : Paths G x y, X^p.val.length

theorem histogram_ledger [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : histogram G x y =
      ∑ l ∈ enumerate G (Fintype.card V) Finset.univ x y, (X : Polynomial ℕ)^l.length := by
  classical
  unfold histogram
  apply Finset.sum_bij (fun p _=>p.val)
  · intro p _; exact (ledger_membership G x y p.val).mpr p.property
  · intro a _ b _;exact Subtype.ext
  · intro l h;exact ⟨⟨l,(ledger_membership G x y l).mp h⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem histogram_bridge [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (x u : V) (v y : W) : histogram (bridge G H u v) (.inl x) (.inr y) =
      X * histogram G x u * histogram H v y := by
  classical
  unfold histogram
  rw [← (bridgeEquiv G H x u v y).sum_comp,Fintype.sum_prod_type,
    mul_comm X (∑ p : Paths G x u, X^p.val.length),mul_assoc,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change X^(p.val.map Sum.inl ++ Sum.inr v :: q.val.map Sum.inr).length = _
  simp [pow_add]
  ring

theorem histogram_self [Fintype V] (G : SimpleGraph V) (x : V) : histogram G x x = 1 := by
  classical
  let p : Paths G x x := ⟨[],.nil _⟩
  have subs : Subsingleton (Paths G x x) := by
    apply (Fintype.card_le_one_iff_subsingleton).mp
    rw [← Nat.card_eq_fintype_card,self_count]
  unfold histogram
  rw [Finset.sum_eq_single p]
  · rfl
  · intro q _ neq
    exact (neq (Subsingleton.elim q p)).elim
  · simp

open LevelTwo.SerialDiamonds in
theorem diamond_histogram : histogram diamond 0 1 = 2*X^2+2*X^3 := by
  rw [histogram_ledger]
  have h : enumerate diamond (Fintype.card (Fin 4)) Finset.univ 0 1 =
    {([2,1] : List (Fin 4)),[3,1],[2,3,1],[3,2,1]} := by decide +kernel
  rw [h]
  simp
  ring

open LevelTwo.SerialDiamonds in
theorem chain_histogram (t : ℕ) :
    histogram (chain t) (entry t) (terminal t) = (2*X^3*(1+X))^t := by
  induction t with
  | zero => simpa [entry,terminal] using histogram_self (chain 0) (entry 0)
  | succ t ih =>
    change histogram (bridge diamond (chain t) 1 (entry t)) (.inl 0) (.inr (terminal t)) = _
    rw [histogram_bridge,diamond_histogram,ih,pow_succ]
    ring

open LevelTwo.SerialDiamonds in
theorem serial_histogram (t : ℕ) :
    histogram (graph t) (.inl ()) (.inr (terminal t)) = X*(2*X^3*(1+X))^t := by
  rw [graph,histogram_bridge,histogram_self,chain_histogram,mul_one]

end MultisetReconstruction
