module
public import CherryExtrema.Results
public section

namespace CherryExtremaChallenge
open CherryExtrema
open scoped BigOperators

theorem source_cherry (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    cherryCount a b = if a = b then W a * (W a + 1) / 2 else W a * W b := CherryExtrema.source_cherry a b ha hb

theorem cherry_extremum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    cherryCount a b ≤ W (a+b-1) ∧
    (cherryCount a b = W (a+b-1) ↔ a = 1 ∨ b = 1 ∨ (a=2 ∧ b=2)) := CherryExtrema.cherry_extremum a b ha hb

theorem graft_inequality (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    W a * W b ≤ W (a+b-1) ∧
    (W a * W b = W (a+b-1) ↔ a = 1 ∨ b = 1 ∨ (a=2 ∧ b=2)) := CherryExtrema.graft_inequality a b ha hb

theorem skeleton_extremum (p : Skeleton) (hp : valid p) :
    (realizations p).card ≤ W ((counts p).sum - (counts p).length + 1) ∧
    ((realizations p).card = W ((counts p).sum - (counts p).length + 1) ↔ optimalWeights p) := CherryExtrema.skeleton_extremum p hp

theorem attained (p : Skeleton) (n : ℕ) (hn : (counts p).length ≤ n) :
    ∃ q : Skeleton, sameSkeleton p q ∧ valid q ∧ (counts q).sum = n ∧
      (realizations q).card = W (n - (counts p).length + 1) := CherryExtrema.attained p n hn

end CherryExtremaChallenge
