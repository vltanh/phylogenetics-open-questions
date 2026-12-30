module

public import SoftwiredCounting.FormulaDefs
public import SoftwiredCounting.Tapes

@[expose] public section

namespace SoftwiredCounting

theorem signed_truth {x : ℕ} (a : Fin x → Bool) (v : Fin x × Bool) :
    signedAssignment a (signedIndex v) = true ↔ a v.1 = v.2 := by
  rcases v with ⟨i, _ | _⟩ <;>
    simp only [signedAssignment, signedIndex, Bool.false_eq_true, ↓reduceIte,
      Fin.append_left, Fin.append_right]
  simp

theorem doubled_mixed {x d c : ℕ} (H : Formula x d c) (b : Fin (x + x) → Bool) :
    (∀ e, Mixed (doubledPanel H) b e) ↔
      ∀ j : Fin (x + c), ∀ u : Bool, ∃ g s, valueAt b (panelPort H j g s) = u := by
  unfold Mixed marked doubledPanel
  constructor
  · intro h j
    simpa only [Fin.append_left] using h (j.castAdd (x+c))
  · intro h e
    cases e using Fin.addCases <;> simpa only [Fin.append_left,Fin.append_right] using h _

theorem signed_reconstruction {x d c : ℕ} (H : Formula x d c) (b : Fin (x + x) → Bool)
    (hb : ∀ e, Mixed (doubledPanel H) b e) :
    signedAssignment (fun i => b (i.castAdd x)) = b := by
  funext k
  cases k using Fin.addCases with
  | left i => simp [signedAssignment]
  | right i =>
    simp only [signedAssignment, Fin.append_right]
    obtain ⟨_,s,hs⟩ := (doubled_mixed H b).mp hb (i.castAdd c) (!b (i.castAdd x))
    cases s with
    | false => simpa [panelPort, signedIndex, valueAt] using hs.symm
    | true => simp [panelPort, signedIndex, valueAt] at hs

theorem signed_satisfaction {x d c : ℕ} (H : Formula x d c) (a : Fin x → Bool) :
    (∀ e, Mixed (doubledPanel H) (signedAssignment a) e) ↔ Satisfies H a := by
  rw [doubled_mixed]
  constructor
  · intro h j
    obtain ⟨g,s,hs⟩ := h (j.natAdd x) true
    simp only [panelPort, Fin.append_right] at hs
    cases g <;> cases s
    · contradiction
    · exact ⟨0,(signed_truth _ _).mp hs⟩
    · exact ⟨1,(signed_truth _ _).mp hs⟩
    · exact ⟨2,(signed_truth _ _).mp hs⟩
  · intro h j u
    cases j using Fin.addCases with
    | left i =>
      refine ⟨false,decide (a i = u),?_⟩
      simp only [panelPort,Fin.append_left,valueAt,signedAssignment,signedIndex]
      cases h₀ : a i <;> cases u <;>
        simp only [decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Fin.append_left, Fin.append_right, h₀] <;> rfl
    | right j =>
      simp only [panelPort, Fin.append_right]
      cases u
      · exact ⟨false,false,rfl⟩
      obtain ⟨k,hk⟩ := h j
      have hv := (signed_truth _ _).mpr hk
      fin_cases k
      · exact ⟨false,true,hv⟩
      · exact ⟨true,false,hv⟩
      · exact ⟨true,true,hv⟩

theorem projected_models {x d c : ℕ} (H : Formula x d c) :
    projections (doubledPanel H) = models H := by
  classical
  ext w
  simp only [projections, models, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨(fun i => b (i.castAdd x)),(signed_satisfaction H _).mp ?_,rfl⟩
    rw [signed_reconstruction H b hb]
    exact hb
  · rintro ⟨a,ha,rfl⟩
    exact ⟨signedAssignment a,(signed_satisfaction H a).mpr ha,
      by funext i; simp [view,doubledPanel,signedAssignment]⟩

theorem model_decoder {x d c t q : ℕ} (H : Formula x d c)
    (F : Finset (Tape d ((x + c) + (x + c)) t q))
    (hr : Routed (doubledPanel H) t q F) (ht : x + x < t)
    (hq : 2 + d + ((x + c) + (x + c)) * t ≤ q) :
    F.card / (2 * 2 ^ q) / (2 ^ t) ^ ((x + c) + (x + c)) = (models H).card := by
  rw [routed_decode _ _ hr ht hq, projected_models]

end SoftwiredCounting
