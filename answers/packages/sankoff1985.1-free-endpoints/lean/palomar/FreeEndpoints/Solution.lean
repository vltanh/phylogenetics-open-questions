module
public import FreeEndpoints.Examples
public section

namespace FreeEndpointsChallenge
open FreeEndpoints Finset
open scoped Classical
variable {r : ℕ}

theorem tables_exact {r : ℕ} (rows : 2 ≤ r) (m : Model r) :
    (∃ v, recurrences m v) ∧
    ∀ v, recurrences m v →
      least {z | ∃ folds alignment, admissible m folds alignment ∧
          z = jointValue m folds alignment} (v.exterior (fun _ => 0)) ∧
      (v.exterior (fun _ => 0) ≠ ⊤ →
        ∃ folds alignment, admissible m folds alignment ∧
          jointValue m folds alignment = v.exterior (fun _ => 0)) :=
  FreeEndpoints.tables_exact rows m

theorem reconstruct_ancestral_columns {r w : ℕ} (m : Model r)
    (tree : PhylogenyCost r w) (alignment : List (Column r))
    (scoreIsMinimum : ∀ col, IsLeast
      {z | ∃ a, correctTerminalLabels tree col a ∧ z = assignmentCost tree a}
      (m.columnCost col)) :
    ∃ assignments : List (Assignment w),
      List.Forall₂ (fun col a =>
        let labels := fun t => (col t).map (m.symbol t)
        correctTerminalLabels tree labels a ∧ assignmentCost tree a = m.columnCost labels)
        alignment assignments :=
  FreeEndpoints.reconstruct_ancestral_columns m tree alignment scoreIsMinimum

theorem schedule (row : Fin r) (m : Model r) (v : Tables r)
    (ed : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (a b : Positions r) (box : validBox m a b) (n : ℕ)
    (xs : Fin r → List ℕ) (len : ∀ t, (xs t).length = n)
    (ordered : ∀ t, (xs t).Pairwise (· < ·))
    (bounds : ∀ t i, i ∈ xs t → a t ≤ i ∧ i ≤ b t) :
    ∃ cols, alignedBox a b cols ∧
      ∀ k < n, ∃ col ∈ cols, ∀ t, col t = (xs t)[k]? :=
  FreeEndpoints.schedule row m v ed a b box n xs len ordered bounds

theorem auxiliary (row : Fin r) (m : Model r) (v : Tables r)
    (ed : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (folds : Fin r → List Arc)
    (valid : ∀ t, validFold (m.length t) (folds t))
    (same : ∀ t u, shape (folds t) = shape (folds u)) :
    ∃ cols, admissible m folds cols :=
  FreeEndpoints.auxiliary row m v ed folds valid same

theorem quiet (m : Model r) (v : Tables r) (hv : recurrences (muted m) v)
    (a b : Positions r) (box : validBox m a b) : v.D a b = 0 :=
  FreeEndpoints.quiet m v hv a b box

theorem muted_value (m : Model r) (f : Fin r → List Arc) (cols : List (Column r)) :
    jointValue (muted m) f cols = ∑ t, foldEnergy m t (f t) :=
  FreeEndpoints.muted_value m f cols

theorem free_optimum (rows : 2 ≤ r) (m : Model r) :
    (∃ v e, tables m v e) ∧
    ∀ v e, tables m v e →
      IsLeast {z | ∃ f a, free m f a ∧ z = jointValue m f a} (result m v e) ∧
      result m v e ≠ ⊤ :=
  FreeEndpoints.free_optimum rows m

theorem contraction (v : Tables r) (ts : List (Fin r)) (uniq : ts.Nodup)
    (x : Box r) (z c : Cost) :
    z ≤ contract v ts x + c ↔
    ∀ y : Box r, (∀ t ∈ ts, inside (y t) (x t)) →
      (∀ t ∉ ts, y t = x t) →
      z ≤ v.G2 (fun t => (y t).left) (fun t => (y t).right) +
        (∑ t ∈ ts.toFinset, v.wrapper t (x t) (y t).left (y t).right) + c :=
  FreeEndpoints.contraction v ts uniq x z c

theorem groups_fast (m : Model r) (v : Tables r) (hv : recurrences (muted m) v)
    (i j : Positions r) (box : arcBox m i j) :
    v.G2 i j = appendLast m v i j :=
  FreeEndpoints.groups_fast m v hv i j box

theorem folds_fast (m : Model r) (v : Tables r) (hv : recurrences (muted m) v)
    (a b : Positions r) (box : arcBox m a b)
    (ts : List (Fin r)) (unique : ts.Nodup) (full : ∀ t, t ∈ ts) :
    v.F a b = min (∑ t, v.hairpin t ⟨a t,b t⟩) (contract v ts (boxOf a b)) :=
  FreeEndpoints.folds_fast m v hv a b box ts unique full

theorem external_example :
    removal 7 [⟨1,7⟩,⟨2,6⟩] ⟨1,7⟩ ⟨2,6⟩ [⟨1,5⟩] ⟨1,5⟩ :=
  FreeEndpoints.external_example

theorem multiloop_example :
    removal 14 [⟨1,14⟩,⟨2,8⟩,⟨3,7⟩,⟨9,13⟩] ⟨2,8⟩ ⟨3,7⟩
      [⟨1,12⟩,⟨2,6⟩,⟨7,11⟩] ⟨2,6⟩ ∧
    children [⟨1,12⟩,⟨2,6⟩,⟨7,11⟩] ⟨1,12⟩ = [⟨2,6⟩,⟨7,11⟩] :=
  FreeEndpoints.multiloop_example

theorem resource_exponents (r n : ℕ) (rows : 2 ≤ r) (pos : 1 ≤ n) :
    n ^ 6 ≤ n ^ (3*r) ∧ n ^ 4 ≤ n ^ (2*r) ∧
    n ^ (2*r) * n ^ 2 ≤ n ^ (3*r) ∧ n ^ (2*r) * n ^ r = n ^ (3*r) :=
  FreeEndpoints.resource_exponents r n rows pos

end FreeEndpointsChallenge
