module

public import LikelihoodMST.Geometry
public import LikelihoodMST.Path
public import LikelihoodMST.Fitting
public import LikelihoodMST.Spanning
public import LikelihoodMST.Grid
public import LikelihoodMST.Steiner

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Marginal guarantee under cover, graph and decoding certificates. Paper `prop:transfer`. -/
theorem marginal_transfer {I E A J G V B F : Type} [Fintype I] [Fintype E] [Fintype A]
    [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq G]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (q : ℕ) (ξ β ε : ℝ) (hξ : 0 ≤ ξ) (hx : ξ ≤ 1) (hβ : 1 ≤ β) (he : 5*β*ξ ≤ ε)
    (hres : Restricted (.join (.here i) u) q ξ)
    (hgap : 1/2 ≤ loss K X Finset.univ (.join (.here i) u))
    (endpts : G → V × V) (label : I → V) (price : G → ℝ) (hprice : ∀ g, 0 ≤ price g)
    (hblocks : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ q →
      ∃ D : Finset G, Links endpts label D s ∧
        (∑ g ∈ D, price g) ≤ (1+ξ) * loss K X s (.join (.here i) u) + ξ / Fintype.card I)
    (out : Finset G) (hlinks : Links endpts label out Finset.univ)
    (hgraph : ∀ D : Finset G, Links endpts label D Finset.univ →
      (∑ g ∈ out, price g) ≤ β * ∑ g ∈ D, price g)
    (part : B → Finset G) (split : out = Finset.univ.biUnion part)
    (hd : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (P : B → J → ℝ) (hpos : ∀ b j, 0 < P b j)
    (hpaid : ∀ b, (∑ j, -Real.log (P b j)) ≤ ∑ g ∈ part b, price g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (_hobs : observations t' = (Finset.univ : Finset I).val) (_hbal : Balanced K')
    (hdecode : ∀ j, mass K' (X j) Finset.univ t' = ∏ b, P b j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links endpts label out Finset.univ ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤
      (β + ε) * (loss K X Finset.univ (.join (.here i) u) + root) := by
  let t := Tree.join (.here i) u
  let L := loss K X Finset.univ t
  obtain ⟨w, hw⟩ := allocate K hK X i u h
  have bound := graph_transfer t (fun s => loss K X s t) w hw q ξ β hξ
    (by linarith) hres endpts label price hprice hblocks out hgraph
  have costs := decode_parts price out part split hd P hpos hpaid
  have fitCost : loss K' X Finset.univ t' ≤ ∑ g ∈ out, price g := by
    simpa only [loss, hdecode] using costs
  refine ⟨hlinks, fun j => ?_, ?_⟩
  · rw [hdecode]
    exact Finset.prod_pos fun b _ => hpos b j
  change 1/2 ≤ L at hgap
  have hL : 0 ≤ L := by linarith
  have small : (1 + ξ)^2 * L + ξ ≤ (1 + 5 * ξ) * L := by
    have t1 := mul_nonneg (mul_nonneg hξ (sub_nonneg.mpr hx)) hL
    have t2 := mul_nonneg hξ (sub_nonneg.mpr hgap)
    nlinarith only [t1, t2]
  have hscale : β * (1 + 5 * ξ) ≤ β + ε := by linarith only [he]
  have hrootScale : 1 ≤ β + ε := by nlinarith
  have total : loss K' X Finset.univ t' ≤ (β + ε) * L :=
    calc
      _ ≤ β * ((1 + ξ)^2 * L + ξ) := fitCost.trans bound
      _ ≤ β * ((1 + 5 * ξ) * L) := mul_le_mul_of_nonneg_left small (by linarith)
      _ ≤ (β + ε) * L := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hscale hL
  rw [mul_add]
  exact add_le_add total (le_mul_of_one_le_left hroot hrootScale)

/-- Fitted spanning tree bound for symmetric tree messages. Paper `ext:mst`. -/
theorem symmetric_spanning {I E F A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (hm : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A) (hk : 0 < Fintype.card J)
    (θ : E → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (X : J → I → A) (i : I) (u : Tree I E)
    (ho : observations (.join (.here i) u) = (Finset.univ : Finset I).val)
    (he : (branches u).Nodup)
    (h : ∀ j, 0 < mass (fun e => symmetric (θ e)) (X j) Finset.univ (.join (.here i) u))
    (W : I × I → ℝ)
    (hw : ∀ g, W g = weight (Fintype.card A) (Fintype.card J) (mismatches X g))
    (D : Finset (I × I)) (hlinks : Links id id D (Finset.univ : Finset I))
    (hmin : ∀ H : Finset (I × I), Links id id H (Finset.univ : Finset I) →
        (∑ g ∈ D, W g) ≤ ∑ g ∈ H, W g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (hobs : observations t' = (Finset.univ : Finset I).val) (hbal : Balanced K')
    (hlift : ∀ j, mass K' (X j) Finset.univ t' =
        ∏ g ∈ D, fittedEntry (Fintype.card A) (Fintype.card J) X g j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links id id D (Finset.univ : Finset I) ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤ factor (Fintype.card I) *
      (loss (fun e => symmetric (θ e)) X Finset.univ (.join (.here i) u) + root) := by
  obtain ⟨hK, hp⟩ := symmetric_pair hr θ hθ X i u ho h
  obtain ⟨order, load⟩ := tour_exists (.join (.here i) u) ho (by simpa [branches] using he)
  exact spanning_bound (fun e => symmetric (θ e)) hK X i u h _ _ _ hm hr hk rfl rfl
    order load hp W hw D hlinks hmin t' K' hobs hbal hlift root hroot

end LikelihoodMST
