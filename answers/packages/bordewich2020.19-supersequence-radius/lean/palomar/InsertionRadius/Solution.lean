module
public import InsertionRadius.Results
public section

namespace InsertionRadiusChallenge
open InsertionRadius

theorem candidate_count (cap : Nat) (w t : Word) :
    (candidates cap w t).length ≤ cap - t.length + 1 :=
  InsertionRadius.candidate_count cap w t

theorem candidate_insertion (cap : Nat) (w t v : Word) (hv : v ∈ candidates cap w t) :
    w.Sublist v ∧ v.length = w.length + 1 :=
  InsertionRadius.candidate_insertion cap w t v hv

theorem preserve_witness (cap : Nat) (w t x : Word) (hw : w.Sublist x)
    (ht : t.Sublist x) (hl : x.length ≤ cap) (hm : ¬ t.Sublist w) :
    ∃ v ∈ candidates cap w t, v.Sublist x :=
  InsertionRadius.preserve_witness cap w t x hw ht hl hm

theorem decision (f : Family) (cap : Nat) :
    (solve f cap).isSome = true ↔ feasible f cap :=
  InsertionRadius.decision f cap

theorem returned_witness (f : Family) (cap : Nat) (x : Word) (hx : solve f cap = some x) :
    x.length ≤ cap ∧ covers f x :=
  InsertionRadius.returned_witness f cap x hx

theorem node_bound (f : Family) (cap : Nat) (h : (anchor f).length ≤ cap) :
    nodes f cap (cap - (anchor f).length) (anchor f) ≤
      treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) :=
  InsertionRadius.node_bound f cap h

theorem small_obstruction (f : Family) (cap : Nat) (hn : f ≠ [])
    (hl : (anchor f).length ≤ cap) (h : ¬ feasible f cap) :
    ∃ sub : Family, sub.Sublist f ∧ ¬ feasible sub cap ∧
      sub.length ≤ 1 + treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) :=
  InsertionRadius.small_obstruction f cap hn hl h

theorem empty_feasible (cap : Nat) : feasible [] cap :=
  InsertionRadius.empty_feasible cap

theorem representative {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (F : Finset α) {δ : Type} [DecidableEq δ] (profile : α → δ)
    (K : α → Finset β) (q : γ → Finset β) (accept : α → γ → Prop) (b d : ℕ)
    (bk : ∀ t ∈ F, (K t).card ≤ b) (dq : ∀ x, (q x).card ≤ d)
    (transfer : ∀ x, ∀ s ∈ F, ∀ t ∈ F, profile s = profile t →
      K s ∩ q x ⊆ K t → accept s x → accept t x) :
    ∃ S ⊆ F, S.card ≤ (F.image profile).card * treeBound b d ∧ sufficient F S accept :=
  InsertionRadius.representative F profile K q accept b d bk dq transfer

theorem free_window (M : Finset ℕ) (w n : ℕ) (pos : 0 < w) (h : M.card < n) :
    ∃ j < n, ∀ b ∈ M, b < j*w ∨ (j+1)*w ≤ b :=
  InsertionRadius.free_window M w n pos h

theorem zero_displacement (f : ℕ → ℕ) (a b l D : ℕ) (lo : a ≤ b+D) (hi : b ≤ a+D)
    (aper : ∀ p, 0 < p → p ≤ D → ¬windowPeriod f a l p)
    (matchRun : ∀ i < l, f (a+i) = f (b+i)) : a = b :=
  InsertionRadius.zero_displacement f a b l D lo hi aper matchRun

theorem period_cut (f : ℕ → ℕ) (a b p : ℕ) (cyc : primitivePeriod f p)
    (matchRun : ∀ i < 2*p, f (a+i) = f (b+i)) :
    ∃ j < p, (a+j)%p = 0 ∧ (b+j)%p = 0 :=
  InsertionRadius.period_cut f a b p cyc matchRun

theorem slide_cost {u s t x : Word} {a n : ℕ} (h : Slides u a a n s t x) : Path n t x :=
  InsertionRadius.slide_cost h

theorem transport_cost {s t x : Word} {n : ℕ} (h : transport n s t x) : Path n t x :=
  InsertionRadius.transport_cost h

theorem center_sample {β δ : Type} [DecidableEq β] [DecidableEq δ]
    (F : Finset Word) (w : Word) (hw : w ∈ F) (r : ℕ) (profile : Word → δ)
    (K : Word → Finset β) (q : Word → Finset β) (b d : ℕ)
    (bk : ∀ t ∈ F, (K t).card ≤ b) (dq : ∀ x, (q x).card ≤ d)
    (cuts : ∀ x, Path r w x → ∀ s ∈ F, ∀ t ∈ F, profile s = profile t →
      K s ∩ q x ⊆ K t → Path r s x → transport r s t x) :
    ∃ S ⊆ F, S.card ≤ (F.image profile).card * treeBound b d + 1 ∧ sufficient F S (Path r) :=
  InsertionRadius.center_sample F w hw r profile K q b d bk dq cuts

theorem sync_spec {q : ℕ} (A : Finset ℕ) (v : Fin q → Word) (b : Fin q → ℕ) (h : ℕ) :
    sync A v b h ↔ ∃ x : Word, x.length ≤ h ∧ (∀ a ∈ x, a ∈ A) ∧ ∀ i, Path (b i) (v i) x :=
  InsertionRadius.sync_spec A v b h

theorem center_decision {q : ℕ} (A : Finset ℕ) (ha : A.Nonempty) (v : Fin q → Word)
    (inside : ∀ i, ∀ c ∈ v i, c ∈ A) (w : Fin q) (r : ℕ) :
    sync A v (fun _ => r) ((v w).length+r) ↔ ∃ x, ∀ i, Path r (v i) x :=
  InsertionRadius.center_decision A ha v inside w r

theorem choice_price {k : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}
    (G : Edges) (h : assignment (k+1) V f) :
    priced (k+1) (k+1) (choiceText f) (instanceRows k V G) +
      ((k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f) =
      (instanceRows k V G).card*(k+1) :=
  InsertionRadius.choice_price G h

theorem force_code {k l : ℕ} {V : Finset ℕ} {G : Edges} {x : Text} (h : priced l (k+1) x (instanceRows k V G) +
        (k+1)*multiplicity (k+1) (edgeList k V G) ≤ (instanceRows k V G).card*(k+1)) :
    l = k+1 ∧ ∃ f, assignment (k+1) V f ∧ ∀ i < k+1, x i = choiceText f i :=
  InsertionRadius.force_code h

theorem median_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, choiceBudget k V G l x :=
  InsertionRadius.median_reduction k V G hv

theorem median_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    l = k+1 ∧ ∀ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) ≤ k+1 :=
  InsertionRadius.median_radius k V G hv l x opt

theorem distinct_rows (m : ℕ) (h : 3 ≤ m) (r s : Row)
    (same : ∀ i < m, rowText r i = rowText s i) : r = s :=
  InsertionRadius.distinct_rows m h r s same

theorem exact_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    ∃ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) = k+1 :=
  InsertionRadius.exact_radius k V G hv l x opt

end InsertionRadiusChallenge
