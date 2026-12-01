module
public import ProjectedWavefront.Results
public section
noncomputable section

namespace ProjectedWavefrontChallenge
open ProjectedWavefront

theorem gaps_necessary (d : Price α) (hd : zeroDiag d)
    (contract : ∀ A : Aln α 2, spell A 0 ≠ [] → spell A 1 ≠ [] →
      pairSum d (clipped (fun _ => 1) A) 0 1 ≤ pairSum d A 0 1) : sides d := by
  exact ProjectedWavefront.gaps_necessary d hd contract

theorem column_credit (d : Price α) (gL gR : Nat) (hd : zeroDiag d)
    (hL : ∀ a, d (some a) none = gL) (hR : ∀ a, d none (some a) = gR)
    (l r : Bool) (x y : Option α) :
    d (clipOne l x) (clipOne r y) + credit (remains l x) (remains r y) gL gR ≤
      d x y + credit l r gL gR := by
  exact ProjectedWavefront.column_credit d gL gR hd hL hR l r x y

theorem first_clip (d : Price α) (hd : zeroDiag d) (hc : sides d) (A : Aln α 2)
    (h0 : spell A 0 ≠ []) (h1 : spell A 1 ≠ []) :
    pairSum d (clipped (fun _ => 1) A) 0 1 ≤ pairSum d A 0 1 := by
  exact ProjectedWavefront.first_clip d hd hc A h0 h1

theorem last_clip (d : Price α) (hd : zeroDiag d) (hc : sides d) (A : Aln α 2)
    (h0 : spell A.reverse 0 ≠ []) (h1 : spell A.reverse 1 ≠ []) :
    pairSum d (clipped (fun _ => 1) A.reverse).reverse 0 1 ≤ pairSum d A 0 1 := by
  exact ProjectedWavefront.last_clip d hd hc A h0 h1

theorem multi_clip (d : Prices α k) (hd : ∀ i j, i < j → sides (d i j) ∧ zeroDiag (d i j))
    (A : Aln α k) (w : Words α k) (ha : valid A w) (r : Nat) (hr : ∀ i,r ≤ (w i).length) :
    valid (clipped (fun _ => r) A) (fun i => (w i).drop r) ∧
      cost d (clipped (fun _ => r) A) ≤ cost d A := by
  exact ProjectedWavefront.multi_clip d hd A w ha r hr

theorem dominance (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (x : Pos k) (r : Nat) (h : bounded w (shift x r)) (A B C : Aln α k)
    (ha : valid A («prefix» w x)) (hb : valid B («prefix» w (shift x r)))
    (hc : valid C (suffix w x)) (cheaper : cost d B ≤ cost d A) :
    ∃ Z, valid Z (suffix w (shift x r)) ∧ cost d B + cost d Z ≤ cost d A + cost d C := by
  exact ProjectedWavefront.dominance d hd w x r h A B C ha hb hc cheaper

theorem common_cancel (d : Price α) (hd : zeroDiag d) (hc : sides d)
    (u v : List α) (a : α) :
    pairOpt d (a::u) (a::v) = pairOpt d u v ∧
    pairOpt d (u++[a]) (v++[a]) = pairOpt d u v := by
  exact ProjectedWavefront.common_cancel d hd hc u v a

theorem run_in_region (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) (x : Pos k) (r : Nat)
    (hx : region d w U x) (run : common w c x r) : region d w U (shift x r) := by
  exact ProjectedWavefront.run_in_region d hd w c U x r hx run

theorem allowed_prefix (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (A B : Aln α k) (x : Pos k) (hbound : bounded w x)
    (ha : valid A («prefix» w x)) (hb : valid B (suffix w x)) (U : Nat)
    (budget : cost d A + cost d B ≤ U) : region d w U x := by
  exact ProjectedWavefront.allowed_prefix d hd w A B x hbound ha hb U budget

theorem farthest_unique (c : Fin k) (x y : Pos k) (h : diag c x = diag c y)
    (le : x c ≤ y c) (ge : y c ≤ x c) : x = y := by
  exact ProjectedWavefront.farthest_unique c x y h le ge

theorem search_value (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (hk : 2 ≤ k) (c : Fin k) (U : Nat) :
    result d w c U = if optimum d w ≤ U then some (optimum d w) else none := by
  exact ProjectedWavefront.search_value d hd w hk c U

theorem proper_separations (k m : Nat) (hm : 0 < m) (hk : m < k) :
    k-1 ≤ m*(k-m) := by
  exact ProjectedWavefront.proper_separations k m hm hk

theorem band (d : Prices α k) (hd : allowedPrices d) (hk : 2 ≤ k)
    (g : Nat) (hg : 0 < g) (gap : ∀ i j, i < j → ∀ a : α,
      g ≤ d i j (some a) none ∧ g ≤ d i j none (some a))
    (A : Aln α k) (w : Words α k) (ha : valid A w) (i j : Fin k) :
    Nat.dist ((w i).length) ((w j).length) ≤ cost d A / ((k-1)*g) := by
  exact ProjectedWavefront.band d hd hk g hg gap A w ha i j

theorem key_count (k b R : Nat) :
    Fintype.card (Fin (b+1) × (Fin (k-1) → Fin (2*R+1))) =
      (b+1)*(2*R+1)^(k-1) := by
  exact ProjectedWavefront.key_count k b R

end ProjectedWavefrontChallenge
