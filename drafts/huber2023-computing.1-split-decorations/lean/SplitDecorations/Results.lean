module
public import SplitDecorations.Defs
public noncomputable section

namespace SplitDecorations

theorem mu_support {n : ℕ} (M : Multiset (Fin n → ℕ)) :
    (∃ D : Digraph n, treeChild D ∧ mu D=M) ↔
    ∃ D : Digraph n, treeChild D ∧ reduced D ∧ (mu D).toFinset=M.toFinset := by
  sorry

theorem mu_unique {n : ℕ} {D F : Digraph n} (hd : treeChild D) (hf : treeChild F)
    (hm : mu D=mu F) : diIso D F := by
  sorry

theorem decode_in_class {n : ℕ} {C : Code} (hc : good n C) :
    binary (decode n C) ∧ bounded (decode n C) 2 := by
  sorry

theorem encode_complete {n : ℕ} {G : Graph n} (hg : binary G) (hk : bounded G 2) :
    ∃ C : Code, good n C ∧ isomorphic G (decode n C) := by
  sorry

theorem encoding_exact {n : ℕ} {C D : Code} (hc : good n C) (hd : good n D) :
    isomorphic (decode n C) (decode n D) ↔ same C D := by
  sorry

theorem fibre_size {n : ℕ} {S : System} (r : ℕ) (hs : skeleton n S) :
    ∃ f : Fin (coefficient n S r) → Graph n,
      (∀ i, fibre n S r (f i)) ∧
      (∀ i j, isomorphic (f i) (f j) → i=j) ∧
      ∀ G, fibre n S r G → ∃ i, isomorphic G (f i) := by
  sorry

theorem generator_bounds {degrees : List ℕ} {e r : ℕ} (hd : ∀ d ∈ degrees, 3≤d)
    (hs : degrees.sum=2*e) (hr : r+degrees.length=e+1) :
    degrees.length+2≤2*r ∧ e+3≤3*r := by
  sorry

theorem directed_bridge {n : ℕ} {D : Digraph n} {e : ℕ × ℕ} (hd : rooted D)
    (he : e ∈ D.arcs) (hb : ¬cutReach D e e.1 e.2) :
    cutReach D e D.root e.1 ∧ ∃ i, cutReach D e e.2 (D.lab i) := by
  sorry

end SplitDecorations
