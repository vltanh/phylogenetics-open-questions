module

public import BiconvexInput.Connected
public import BiconvexInput.Hidden

@[expose] public section
namespace BiconvexInput

theorem cover_unique {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : BiGraph L R) (a b : ℕ) (x : CoverNumber E a) (y : CoverNumber E b) :
    a = b := by
  obtain ⟨A,B,h,e⟩ := x.1
  obtain ⟨U,V,g,f⟩ := y.1
  exact le_antisymm ((x.2 U V g).trans f.le) ((y.2 A B h).trans e.le)

theorem hidden_certificate {k : ℕ} (hk : 0 < k) :
    Connected (stair k) ∧ Biconvex (stair k) ∧ CoverNumber (stair k) (24*k) ∧
    ∀ i : Fin k, Connected (shifted i) ∧ Biconvex (shifted i) ∧
      CoverNumber (shifted i) (24*k-1) ∧
      ∀ s h, Function.Injective (front i s h false) ∧ Function.Injective (front i s h true) ∧
        (∀ j, near (stairL k) (stairR k) s (point i s h) (front i s h false j) ∧
          near (shiftL k i.val) (shiftR k i.val) s (point i s h) (front i s h true j)) ∧
        ∀ y, rest (stairL k) (stairR k) i s h false y ↔
          rest (shiftL k i.val) (shiftR k i.val) i s h true y := by
  exact ⟨stair_connected hk,stair_biconvex k,stair_cover k,fun i =>
    ⟨shifted_connected i,shifted_biconvex i,shifted_cover i,fun s h =>
      ⟨front_injective i s h false,front_injective i s h true,front_neighbors i s h,
        same_remainder i s h⟩⟩⟩

theorem list_cover_lower {k : ℕ} (hk : 0 < k) {S : Type*} [Fintype S]
    (weight : S → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (D : S → Scan k) (ε : ℝ)
    (h : ∀ σ, expectation weight (fun s =>
      bit (¬ CoverNumber (stair k) (scanValue σ none (D s)))) ≤ ε)
    (g : ∀ σ i, expectation weight (fun s =>
      bit (¬ CoverNumber (shifted i) (scanValue σ (some i) (D s)))) ≤ ε) :
    ∃ σ, (1-2*ε)*k*(k+2)/2 ≤ scanCost weight D σ := by
  obtain ⟨_,_,a,b⟩ := hidden_certificate hk
  have x (v : ℕ) : CoverNumber (stair k) v ↔ v = 24*k :=
    ⟨fun t => cover_unique _ _ _ t a,fun e => e.symm ▸ a⟩
  have y (i : Fin k) (v : ℕ) : CoverNumber (shifted i) v ↔ v = 24*k-1 :=
    ⟨fun t => cover_unique _ _ _ t (b i).2.2.1,fun e => e.symm ▸ (b i).2.2.1⟩
  exact hidden_randomized weight hw hsum D ε
    (fun σ => by simpa only [x,ne_eq,scanError] using h σ)
    (fun σ i => by simpa only [y,ne_eq,scanError] using g σ i)

end BiconvexInput
