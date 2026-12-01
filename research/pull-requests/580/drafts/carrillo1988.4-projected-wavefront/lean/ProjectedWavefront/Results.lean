module
public import ProjectedWavefront.Defs
public section
noncomputable section
namespace ProjectedWavefront

theorem gaps_necessary (d : Price α) (hd : zeroDiag d)
    (contract : ∀ A : Aln α 2, spell A 0 ≠ [] → spell A 1 ≠ [] →
      pairSum d (clipped (fun _ => 1) A) 0 1 ≤ pairSum d A 0 1) : sides d := by
  constructor
  · intro a b
    have h (x y : α) : d (some y) none ≤ d (some x) none := by
      let A : Aln α 2 := [![some x,none],![some y,some y]]
      have hh := contract A (by simp [A,spell]) (by simp [A,spell])
      simpa [A,clipped,live,pairSum,Fin.exists_fin_two,hd] using hh
    exact Nat.le_antisymm (h b a) (h a b)
  · intro a b
    have h (x y : α) : d none (some y) ≤ d none (some x) := by
      let A : Aln α 2 := [![none,some x],![some y,some y]]
      have hh := contract A (by simp [A,spell]) (by simp [A,spell])
      simpa [A,clipped,live,pairSum,Fin.exists_fin_two,hd] using hh
    exact Nat.le_antisymm (h b a) (h a b)

/-- Credit from the first removed singleton pays for breaking a later match. -/
theorem column_credit (d : Price α) (gL gR : Nat) (hd : zeroDiag d)
    (hL : ∀ a, d (some a) none = gL) (hR : ∀ a, d none (some a) = gR)
    (l r : Bool) (x y : Option α) :
    d (clipOne l x) (clipOne r y) + credit (remains l x) (remains r y) gL gR ≤
      d x y + credit l r gL gR := by
  cases l <;> cases r <;> cases x <;> cases y <;>
    simp [clipOne,credit,remains,hL,hR,hd] <;> omega

theorem first_clip (d : Price α) (hd : zeroDiag d) (hc : sides d) (A : Aln α 2)
    (h0 : spell A 0 ≠ []) (h1 : spell A 1 ≠ []) :
    pairSum d (clipped (fun _ => 1) A) 0 1 ≤ pairSum d A 0 1 := by
  -- Compare the two first occupied columns. The earlier gap pays for any
  -- increase at the later letter, even if that letter was an exact match.
  sorry

theorem last_clip (d : Price α) (hd : zeroDiag d) (hc : sides d) (A : Aln α 2)
    (h0 : spell A.reverse 0 ≠ []) (h1 : spell A.reverse 1 ≠ []) :
    pairSum d (clipped (fun _ => 1) A.reverse).reverse 0 1 ≤ pairSum d A 0 1 := by
  simpa [pairSum,List.map_reverse] using first_clip d hd hc A.reverse h0 h1

theorem multi_clip (d : Prices α k) (hd : ∀ i j, i < j → sides (d i j) ∧ zeroDiag (d i j))
    (A : Aln α k) (w : Words α k) (ha : valid A w) (r : Nat) (hr : ∀ i,r ≤ (w i).length) :
    valid (clipped (fun _ => r) A) (fun i => (w i).drop r) ∧
      cost d (clipped (fun _ => r) A) ≤ cost d A := by
  -- Project to each pair and apply first_clip r times. Removing globally
  -- empty columns has zero cost and leaves the projected row words intact.
  sorry

theorem dominance (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (x : Pos k) (r : Nat) (h : bounded w (shift x r)) (A B C : Aln α k)
    (ha : valid A (prefix w x)) (hb : valid B (prefix w (shift x r)))
    (hc : valid C (suffix w x)) (cheaper : cost d B ≤ cost d A) :
    ∃ Z, valid Z (suffix w (shift x r)) ∧ cost d B + cost d Z ≤ cost d A + cost d C := by
  have hprices : ∀ i j, i < j → sides (d i j) ∧ zeroDiag (d i j) := by
    intro i j hij
    exact ⟨(hd i j hij).1, fun a => ((hd i j hij).2 a a).2 rfl⟩
  have hrs : ∀ i, r ≤ (suffix w x i).length := by
    intro i
    have := h i
    simp [suffix,shift] at *
    omega
  obtain ⟨hz,hcost⟩ := multi_clip d hprices C (suffix w x) hc r hrs
  exact ⟨_, by simpa [suffix,shift,List.drop_drop,Nat.add_comm] using hz, Nat.add_le_add cheaper hcost⟩

theorem common_cancel (d : Price α) (hd : zeroDiag d) (hc : sides d)
    (u v : List α) (a : α) :
    pairOpt d (a::u) (a::v) = pairOpt d u v ∧
    pairOpt d (u++[a]) (v++[a]) = pairOpt d u v := by
  -- Append/prepend the free column for one inequality. Use first_clip or
  -- last_clip on a minimizing alignment for the other inequality.
  sorry

theorem run_in_region (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) (x : Pos k) (r : Nat)
    (hx : region d w U x) (run : common w c x r) : region d w U (shift x r) := by
  -- common_cancel preserves both prefix and suffix pair scores at each step.
  sorry

theorem allowed_prefix (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (A B : Aln α k) (x : Pos k) (hbound : bounded w x)
    (ha : valid A (prefix w x)) (hb : valid B (suffix w x)) (U : Nat)
    (budget : cost d A + cost d B ≤ U) : region d w U x := by
  -- Allocate all nonselected pair costs their independent pairwise minima.
  sorry

theorem farthest_unique (c : Fin k) (x y : Pos k) (h : diag c x = diag c y)
    (le : x c ≤ y c) (ge : y c ≤ x c) : x = y := by
  have eq := Nat.le_antisymm le ge
  funext i
  have hi := congrFun h i
  unfold diag at hi
  omega

theorem search_value (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (hk : 2 ≤ k) (c : Fin k) (U : Nat) :
    result d w c U = if optimum d w ≤ U then some (optimum d w) else none := by
  -- Starting at the origin, follow an optimal continuation through finalized
  -- positive layers. dominance replaces a discarded seed by its retained
  -- representative and free run. Positive layer increments force termination.
  sorry

theorem proper_separations (k m : Nat) (hm : 0 < m) (hk : m < k) :
    k-1 ≤ m*(k-m) := by
  obtain ⟨a,ha⟩ : ∃ a, m = a+1 := ⟨m-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, k-m = b+1 := ⟨k-m-1,by omega⟩
  have hk' : k-1 = a+b+1 := by omega
  rw [hk', hb, ha]
  nlinarith

theorem band (d : Prices α k) (hd : allowedPrices d) (hk : 2 ≤ k)
    (g : Nat) (hg : 0 < g) (gap : ∀ i j, i < j → ∀ a : α,
      g ≤ d i j (some a) none ∧ g ≤ d i j none (some a))
    (A : Aln α k) (w : Words α k) (ha : valid A w) (i j : Fin k) :
    Nat.dist ((w i).length) ((w j).length) ≤ cost d A / ((k-1)*g) := by
  -- Each proper column costs at least (k-1)*g and changes each offset by
  -- at most one. A full column has no effect on the difference.
  sorry

theorem key_count (k b R : Nat) :
    Fintype.card (Fin (b+1) × (Fin (k-1) → Fin (2*R+1))) =
      (b+1)*(2*R+1)^(k-1) := by simp

end ProjectedWavefront
