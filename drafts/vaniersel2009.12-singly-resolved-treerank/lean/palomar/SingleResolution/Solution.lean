module
public import SingleResolution.Results
public section

namespace SingleResolutionChallenge
open SingleResolution

theorem singly_resolved_encoding (X : Taxa) (T : Profile) (hn : 3 ≤ X.card)
    (hd : Dense X T) (hp : Prime X T) :
    ∃ Y R, Y.card ≤ 1200 * X.card ^ 5 ∧ Single Y R ∧
      (∀ k, LevelFit X T k ↔ LevelFit Y R k) ∧
      (∀ k, RankFit X T k ↔ RankFit Y R k) :=
  SingleResolution.singly_resolved_encoding X T hn hd hp

theorem singleton_reflection (X : Taxa) (T : Profile) (hn : X.Nonempty) (ht : Single X T) :
    (∃ N, Reflects N X T) ↔ ∃ a, a.valid ∧ a.labels = X ∧ Data a a = T :=
  SingleResolution.singleton_reflection X T hn ht

theorem free_events_count (X : Taxa) (T : Profile) (N : Network) (ht : Single X T)
    (hn : Fits N X T) :
    ∃ P, FreeEvents T X P ∧ X.card ≤ P.length + Rank N + 1 :=
  SingleResolution.free_events_count X T N ht hn

theorem finite_event_probability (X : Taxa) (hn : 3 ≤ X.card) (q : Nat) (hq : 3 ≤ q) :
    ((WithFree X q).card : ℝ) *
      (3 : ℝ) ^ (q * (q-1) / 2 - q) ≤
    ((Tables X).card : ℝ) * (X.card : ℝ) ^ (2*q) :=
  SingleResolution.finite_event_probability X hn q hq

theorem typical_minimum_level :
    Filter.Tendsto (fun n : Nat => ((NearFull n).card : ℝ) /
      ((Tables (Finset.range n)).card : ℝ)) Filter.atTop (nhds 1) :=
  SingleResolution.typical_minimum_level

end SingleResolutionChallenge
