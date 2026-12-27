module
public import ParsimonyTies.Ties
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem opposite (J : Contrast n r) (T : Graph n) (p : Parameters n) (m : ℕ) :
    expectation (J.flip.test m) T p = - expectation (J.test m) T p := by
  rw [J.flip.identity,J.identity]
  simp only [Contrast.minor,Contrast.flip]
  ring

theorem tests_from_pairs (C : Finset (Graph n)) (e : experiments C r) (m : ℕ)
    (pos : 1 ≤ m) : signedTests C r (m+3) := by
  intro A ha
  obtain ⟨B,hb,ne,O,ra,rb,res,plus,minus,close⟩ := e A ha
  refine ⟨B,hb,ne,O.contrast.test m,?_,?_,?_,?_⟩
  · intro x supp
    exact ⟨⟨ha,fun U hu => O.tied A U ra (res U hu) pos x supp⟩,
      ⟨hb,fun U hu => O.tied B U rb (res U hu) pos x supp⟩⟩
  · intro p hp
    obtain ⟨L,h⟩ := plus p hp
    exact (L.gains h m).1
  · intro p hp
    obtain ⟨L,h⟩ := minus p hp
    have neg := (L.gains h m).1
    rw [opposite] at neg
    exact neg_nonneg.mp neg
  intro p hp ε ep
  obtain ⟨q,hq,cl,L,h,u⟩ := close p hp ε ep
  exact ⟨q,hq,cl,(L.gains h m).2 u⟩

theorem dominance_from_pairs (hk : 4 ≤ k) (C : Finset (Graph n)) (e : experiments C r)
    (D : Rule n r k) (hD : stochastic C D)
    (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T) :
    ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) := by
  refine dominates_of_tests C D hD hSupport ?_
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  rw [hm,Nat.add_comm]
  exact tests_from_pairs C e m (by omega)

theorem inadmissible_from_pairs (hr : 2 ≤ r) (hk : 4 ≤ k)
    (C : Finset (Graph n)) (e : experiments C r)
    (D : Rule n r k) (hD : stochastic C D)
    (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T) :
    ¬ admissible C D := by
  obtain ⟨F,f,weak,win,_⟩ := dominance_from_pairs hk C e D hD hSupport
  obtain ⟨A,ha⟩ := hD.live (fun _ _ => ⟨0,by omega⟩)
  let p : Parameters n := fun _ _ => 1/(r:ℝ)/2
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have legalP : legal r A p := fun _ _ => ⟨by unfold p; positivity,
    half_lt_self (by positivity)⟩
  obtain ⟨q,hq,_,lt⟩ := win A ha p legalP 1 zero_lt_one
  intro good
  exact lt.ne' (good F f weak A ha q hq)

end ParsimonyTies
