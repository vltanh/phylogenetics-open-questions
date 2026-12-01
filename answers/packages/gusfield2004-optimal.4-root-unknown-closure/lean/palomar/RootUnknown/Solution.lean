import RootUnknown.Main

namespace RootUnknown.Palomar
open RootUnknown
universe u v

theorem chooseBest_spec {A : Type u} (P Q : A → Prop) (cost : A → ℕ)
    (a b : Option A) (ha : Optimal P cost a) (hb : Optimal Q cost b) :
    Optimal (fun x => P x ∨ Q x) cost (chooseBest cost a b) := RootUnknown.chooseBest_spec P Q cost a b ha hb

theorem scan_spec {R : Type u} {N : Type v} (G : R × N → Prop)
    (cost : R × N → ℕ) (solve : R → Option (R × N))
    (hs : ∀ r, Optimal (fun p => p.1 = r ∧ G p) cost (solve r))
    (roots : List R) :
    Optimal (fun p => p.1 ∈ roots ∧ G p) cost (scan cost solve roots) := RootUnknown.scan_spec G cost solve hs roots

theorem root_unknown_global {R : Type u} {N : Type v}
    (G W : R × N → Prop) (cost : R × N → ℕ)
    (solve : R → Option (R × N)) (roots : List R)
    (hs : ∀ r, Optimal (fun p => p.1 = r ∧ G p) cost (solve r))
    (hroot : ∀ p, G p → ∃ q, q.1 ∈ roots ∧ G q ∧ cost q ≤ cost p)
    (hglobal : (∃ p, G p) → ∃ p, G p ∧ ∀ q, W q → cost p ≤ cost q) :
    GlobalSpec G W cost (scan cost solve roots) := RootUnknown.root_unknown_global G W cost solve roots hs hroot hglobal

end RootUnknown.Palomar
