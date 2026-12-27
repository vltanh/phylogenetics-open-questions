import Mathlib

open scoped BigOperators

namespace CoreColumns

abbrev Col (n : ℕ) := Fin n → Option ℕ
abbrev Aln (n : ℕ) := List (Col n)
abbrev RefSample (n : ℕ) := ℚ × Aln n

def validColumn {n : ℕ} (c : Col n) : Bool :=
  (List.finRange n).any fun i => (c i).isSome

def residueWord {n : ℕ} (A : Aln n) (i : Fin n) : List ℕ :=
  A.filterMap fun c => c i

def project {n : ℕ} (fixed : Finset (Fin n)) (A : Aln n) : Aln n :=
  ((A.map fun c i => if i ∈ fixed then c i else none)).filter validColumn

def masked {n : ℕ} (W A : Aln n) (free : Finset (Fin n)) : Prop :=
  (∀ c ∈ A, validColumn c = true) ∧
  (∀ i, residueWord A i = residueWord W i) ∧
  project (Finset.univ \ free) A = project (Finset.univ \ free) W

abbrev Prefix (n : ℕ) := Option (Fin n) → ℕ

def goal {n : ℕ} (W : Aln n) (free : Finset (Fin n)) : Prefix n
  | none => (project (Finset.univ \ free) W).length
  | some i => if i ∈ free then (residueWord W i).length else 0

def maskedEdge {n : ℕ} (W : Aln n) (free : Finset (Fin n))
    (u : Prefix n) (c : Col n) (v : Prefix n) : Prop :=
  ∃ advancing : Finset (Option (Fin n)), advancing.Nonempty ∧
    (∀ j ∈ advancing, u j < goal W free j) ∧
    (∀ j, v j = u j + if j ∈ advancing then 1 else 0) ∧
    ∀ i, c i =
      if i ∈ free then
        (if some i ∈ advancing then (residueWord W i)[u (some i)]? else none)
      else if none ∈ advancing then
        (((project (Finset.univ \ free) W)[u none]?).map fun d => d i).join
      else none

inductive Walk {V C : Type} (edge : V → C → V → Prop) : V → List C → V → Prop
  | nil (v : V) : Walk edge v [] v
  | cons {u v w : V} {c : C} {cols : List C} :
      edge u c v → Walk edge v cols w → Walk edge u (c :: cols) w

def countFactor (outside inside : ℕ) : ℚ :=
  1 / ((outside + inside : ℕ) : ℚ)

def realizedScore {n : ℕ} (outside : ℕ) (A R : Aln n) : ℚ :=
  ((A.filter fun c => decide (c ∈ R)).length : ℚ) * countFactor outside R.length

def totalMass {n : ℕ} (samples : List (RefSample n)) : ℚ :=
  (samples.map Prod.fst).sum

def collectReward {n : ℕ} (outside : ℕ) (samples : List (RefSample n))
    (c : Col n) : ℚ :=
  (samples.map fun (w, R) =>
      if c ∈ R then w * countFactor outside R.length else 0).sum / totalMass samples

def expectedScore {n : ℕ} (outside : ℕ) (samples : List (RefSample n))
    (A : Aln n) : ℚ :=
  (samples.map fun (w, R) => w * realizedScore outside A R).sum / totalMass samples

structure RefEdge (n v : ℕ) where
  source : Fin v
  target : Fin v
  column : Col n
  unmarked : ℚ
  marked : ℚ

abbrev History (e : ℕ) := List (Fin e × Bool)

def edgePath {n v e : ℕ} (G : Fin e → RefEdge n v) :
    Fin v → History e → Fin v → Prop
  | u, [], w => u = w
  | u, (i, _) :: rest, w => (G i).source = u ∧ edgePath G (G i).target rest w

def edgeMass {n v e : ℕ} (G : Fin e → RefEdge n v) (P : History e) : ℚ :=
  (P.map fun (i, mark) => if mark then (G i).marked else (G i).unmarked).prod

def marks {n v e : ℕ} (G : Fin e → RefEdge n v) (P : History e) : Aln n :=
  (P.filter Prod.snd).map fun (i, _) => (G i).column

def allColumns {n v e : ℕ} (G : Fin e → RefEdge n v) (P : History e) : Aln n :=
  P.map fun (i, _) => (G i).column

def IsForward {n v e : ℕ} (G : Fin e → RefEdge n v) (s : Fin v) (L : ℕ)
    (F : Fin v → ℕ → ℚ) : Prop :=
  (∀ u k, L < k → F u k = 0) ∧
  ∀ u k, k ≤ L → F u k =
    (if u = s ∧ k = 0 then 1 else 0) +
      ∑ i : Fin e, if (G i).target = u then
        F (G i).source k * (G i).unmarked +
          (if k = 0 then 0 else F (G i).source (k - 1) * (G i).marked)
        else 0

def IsBackward {n v e : ℕ} (G : Fin e → RefEdge n v)
    (t : Fin v) (outside L : ℕ) (B : Fin v → ℕ → ℚ) : Prop :=
  (∀ u k, L < k → B u k = 0) ∧
  ∀ u k, k ≤ L → B u k =
    if u = t then countFactor outside k else
    ∑ i : Fin e, if (G i).source = u then
      (G i).unmarked * B (G i).target k + (G i).marked * B (G i).target (k + 1)
      else 0

def countReward {n v e : ℕ} (G : Fin e → RefEdge n v) (t : Fin v)
    (L : ℕ) (F B : Fin v → ℕ → ℚ) (c : Col n) : ℚ :=
  (∑ i : Fin e, if (G i).column = c then
     ∑ k ∈ Finset.range L, F (G i).source k * (G i).marked * B (G i).target (k + 1)
     else 0) /
  ∑ k ∈ Finset.range (L + 1), F t k

def externalMarginal {d r : ℕ} (prior : Fin d → ℚ) (like : Fin r → Fin d → ℚ)
    (i : Fin r) : ℚ :=
  ∑ s : Fin d, prior s * like i s

def post {d r : ℕ} (prior : Fin d → ℚ) (like : Fin r → Fin d → ℚ)
    (i : Fin r) (s : Fin d) : ℚ :=
  prior s * like i s / externalMarginal prior like i

def sharedFactor {d r : ℕ} (prior : Fin d → ℚ) (P : Fin r → Fin d → ℚ) : ℚ :=
  ∑ s : Fin d, prior s * ∏ i : Fin r, P i s / prior s

def scoreSum {n : ℕ} (q : Col n → ℚ) (A : Finset (Col n)) : ℚ :=
  ∑ c ∈ A, q c

def lowerGain {n : ℕ} (lo hi : Col n → ℚ) (old new : Finset (Col n)) : ℚ :=
  scoreSum lo (new \ old) - scoreSum hi (old \ new)

def candidateWeight {n : ℕ} (lo hi : Col n → ℚ) (old : Finset (Col n))
    (c : Col n) : ℚ :=
  if c ∈ old then hi c else lo c

def two (a b : Option ℕ) : Col 2 :=
  fun i => if i = 0 then a else b

def reversalRefs : List (RefSample 2) :=
  [(3/5, [two (some 1) (some 1), two (some 2) (some 2), two (some 3) (some 3)]),
   (2/5, [two (some 2) (some 1)])]

end CoreColumns
