module
public import QuartetBayes.Results
public section

namespace QuartetBayesChallenge
open QuartetBayes
open scoped BigOperators

theorem binaryCount {n : ℕ} (hn : 4 ≤ n) (a : Fin n) (S : Sides n)
    (hS : Binary a S) : (qs S).card = n.choose 4 :=
  QuartetBayes.binaryCount hn a S hS

theorem riskIdentity {n m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (P : Fin m → Sides n) (S : Sides n) :
    risk w P S = (((qs S).card : ℝ) + ∑ i, w i * ((qs (P i)).card : ℝ))/2 -
      agree w P S :=
  QuartetBayes.riskIdentity w hw hs P S

theorem binaryIdentity {n m : ℕ} (hn : 4 ≤ n) (a : Fin n) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (P : Fin m → Sides n)
    (hP : ∀ i, Binary a (P i)) (S : Sides n) (hS : Binary a S) :
    risk w P S = (n.choose 4 : ℝ) - agree w P S :=
  QuartetBayes.binaryIdentity hn a w hw hs P hP S hS

theorem starOnFour (a : Fin 4) (S : Sides 4) (hS : Binary a S) :
    twoLoss ∅ S = 1/2 :=
  QuartetBayes.starOnFour a S hS

end QuartetBayesChallenge
