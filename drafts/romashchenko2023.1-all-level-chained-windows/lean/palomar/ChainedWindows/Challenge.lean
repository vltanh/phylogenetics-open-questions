import Mathlib

set_option autoImplicit false

namespace ChainedWindowsChallenge

abbrev Interval := ℕ × ℕ
abbrev Word := List ℕ
abbrev Matrix := ℕ → ℕ → ℚ
abbrev Table := Interval → Finset Word

def left (v : Interval) : Interval := (v.1, v.2 / 2)
def right (v : Interval) : Interval := (v.1 + v.2 / 2, v.2 - v.2 / 2)

inductive Reaches : Interval → Interval → Prop
  | refl (v : Interval) : Reaches v v
  | left {v w : Interval} (h : 1 < v.2) (hw : Reaches (left v) w) : Reaches v w
  | right {v w : Interval} (h : 1 < v.2) (hw : Reaches (right v) w) : Reaches v w

def descendants (j h : ℕ) : Finset Interval :=
  if hh : 1 < h then
    insert (j,h) (descendants j (h/2) ∪ descendants (j+h/2) (h-h/2))
  else {(j,h)}
termination_by h
decreasing_by all_goals omega

def nodes (roots : List Interval) : Finset Interval :=
  roots.toFinset.biUnion fun r => descendants r.1 r.2

noncomputable def contexts (roots : List Interval) (rootDemand : Interval → ℚ)
    (v : Interval) : List ℚ := by
  classical
  exact (roots.filter fun r => Reaches r v).map rootDemand

def foldMin (seed : ℚ) (xs : List ℚ) : ℚ := xs.foldr min seed

def minimum : List ℚ → ℚ
  | [] => 0
  | a :: xs => foldMin a xs

noncomputable def demand (roots : List Interval) (rootDemand : Interval → ℚ)
    (v : Interval) : ℚ := minimum (contexts roots rootDemand v)

def words (sigma : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | h+1 => (Finset.range sigma).biUnion fun a =>
      (words sigma h).image (List.cons a)

def score (P : Matrix) (j : ℕ) : Word → ℚ
  | [] => 1
  | a :: w => P j a * score P (j+1) w

def mass (maxima : ℕ → ℚ) (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | h+1 => maxima j * mass maxima (j+1) h

def Normalized (P : Matrix) : Prop := ∀ j a, 0 ≤ P j a ∧ P j a ≤ 1

def select (P : Matrix) (v : Interval) (t : ℚ) (s : Finset Word) : Finset Word :=
  s.filter fun w => t < score P v.1 w

def target (P : Matrix) (sigma : ℕ) (tau : Interval → ℚ) (v : Interval) : Finset Word :=
  select P v (tau v) (words sigma v.2)

def join (s t : Finset Word) : Finset Word :=
  s.biUnion fun u => t.image (fun v => u ++ v)

def step (P : Matrix) (sigma : ℕ) (tau : Interval → ℚ)
    (cache : Table) (v : Interval) : Finset Word :=
  if v.2 = 1 then target P sigma tau v
  else select P v (tau v) (join (cache (left v)) (cache (right v)))

def fill (P : Matrix) (sigma : ℕ) (tau : Interval → ℚ)
    (N : Finset Interval) : ℕ → Table
  | 0 => fun _ => ∅
  | h+1 => fun v =>
      if v ∈ N ∧ v.2 = h+1 then step P sigma tau (fill P sigma tau N h) v
      else fill P sigma tau N h v

def SplitClosed (N : Finset Interval) : Prop :=
  ∀ v ∈ N, 1 < v.2 → left v ∈ N ∧ right v ∈ N

def Coherent (tau : Interval → ℚ) (N : Finset Interval) : Prop :=
  ∀ v ∈ N, 1 < v.2 → tau (left v) ≤ tau v ∧ tau (right v) ≤ tau v


noncomputable def parents (roots : List Interval) (v : Interval) : Finset Interval := by
  classical
  exact (nodes roots).filter fun p => 1 < p.2 ∧ (v = left p ∨ v = right p)

noncomputable def downFill (roots : List Interval) (rootDemand : Interval → ℚ)
    (k : ℕ) : ℕ → (Interval → ℚ)
  | 0 => fun v => if v.2 = k then rootDemand v else 0
  | n+1 => fun v =>
      if v ∈ nodes roots ∧ v.2 + (n+1) = k then
        minimum ((parents roots v).toList.map (downFill roots rootDemand k n))
      else downFill roots rootDemand k n v


def ladder (k : ℕ) : List ℕ :=
  if hk : 1 < k then k :: ladder ((k+1)/2) else [k]
termination_by k
decreasing_by omega

def spectrumOf : List ℕ → Finset ℕ
  | [] => ∅
  | a :: xs => insert a (insert (a-1) (spectrumOf xs))

def spectrum (k : ℕ) : Finset ℕ := spectrumOf (ladder k)

inductive RawCall (M : ℕ → ℚ) (W : Interval) (eps : ℚ) : Interval → ℚ → Prop
  | root : RawCall M W eps W eps
  | left {v : Interval} {t : ℚ} (ht : RawCall M W eps v t) (hv : 1 < v.2) :
      RawCall M W eps (left v) (t / mass M (right v).1 (right v).2)
  | right {v : Interval} {t : ℚ} (ht : RawCall M W eps v t) (hv : 1 < v.2) :
      RawCall M W eps (right v) (t / mass M (left v).1 (left v).2)

theorem children_shorter (v : Interval) (hv : 1 < v.2) :
    0 < (left v).2 ∧ (left v).2 < v.2 ∧
    0 < (right v).2 ∧ (right v).2 < v.2 := by
  sorry

theorem reaches_trans {u v w : Interval} (huv : Reaches u v) (hvw : Reaches v w) :
    Reaches u w := by
  sorry

theorem reaches_length_le {u v : Interval} (h : Reaches u v) : v.2 ≤ u.2 := by
  sorry

theorem reaches_positive {u v : Interval} (h : Reaches u v) (hu : 0 < u.2) :
    0 < v.2 := by
  sorry

theorem reaches_equal_of_length {u v : Interval} (h : Reaches u v)
    (heq : v.2 = u.2) : v = u := by
  sorry

theorem descendants_spec (j h : ℕ) (v : Interval) :
    v ∈ descendants j h ↔ Reaches (j,h) v := by
  sorry

theorem nodes_spec (roots : List Interval) (v : Interval) :
    v ∈ nodes roots ↔ ∃ r ∈ roots, Reaches r v := by
  sorry

theorem nodes_closed (roots : List Interval) : SplitClosed (nodes roots) := by
  sorry

theorem nodes_positive (roots : List Interval) (hp : ∀ r ∈ roots, 0 < r.2)
    (v : Interval) (hv : v ∈ nodes roots) : 0 < v.2 := by
  sorry

theorem foldMin_lt_iff (seed x : ℚ) (xs : List ℚ) :
    foldMin seed xs < x ↔ seed < x ∨ ∃ t ∈ xs, t < x := by
  sorry

theorem minimum_le_member (xs : List ℚ) (a : ℚ) (ha : a ∈ xs) :
    minimum xs ≤ a := by
  sorry

theorem minimum_attained (xs : List ℚ) (hne : xs ≠ []) : minimum xs ∈ xs := by
  sorry

theorem minimum_lt_iff (xs : List ℚ) (hne : xs ≠ []) (x : ℚ) :
    minimum xs < x ↔ ∃ t ∈ xs, t < x := by
  sorry

theorem minimum_antitone {xs ys : List ℚ} (hne : xs ≠ [])
    (hsub : ∀ t ∈ xs, t ∈ ys) : minimum ys ≤ minimum xs := by
  sorry

theorem contexts_nonempty (roots : List Interval) (d : Interval → ℚ)
    (v : Interval) (hv : v ∈ nodes roots) : contexts roots d v ≠ [] := by
  sorry

theorem demand_coherent (roots : List Interval) (d : Interval → ℚ) :
    Coherent (demand roots d) (nodes roots) := by
  sorry

theorem demand_root (roots : List Interval) (d : Interval → ℚ) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (r : Interval) (hr : r ∈ roots) :
    demand roots d r = d r := by
  sorry

theorem score_append (P : Matrix) (j : ℕ) (u v : Word) :
    score P j (u ++ v) = score P j u * score P (j+u.length) v := by
  sorry

theorem score_bounds (P : Matrix) (hP : Normalized P) (j : ℕ) (w : Word) :
    0 ≤ score P j w ∧ score P j w ≤ 1 := by
  sorry

theorem score_factorization (P Q : Matrix) (M : ℕ → ℚ)
    (hPQ : ∀ j a, P j a = M j * Q j a) (j : ℕ) (w : Word) :
    score P j w = mass M j w.length * score Q j w := by
  sorry

theorem normalized_threshold (s t M : ℚ) (hM : 0 < M) :
    t < M*s ↔ t/M < s := by
  sorry

theorem minimum_cache_union (P : Matrix) (v : Interval) (seed : ℚ)
    (ts : List ℚ) (s : Finset Word) (w : Word) :
    w ∈ select P v (foldMin seed ts) s ↔
      w ∈ select P v seed s ∨ ∃ t ∈ ts, w ∈ select P v t s := by
  sorry

theorem mem_words_succ (sigma h a : ℕ) (w : Word) :
    a :: w ∈ words sigma (h+1) ↔ a < sigma ∧ w ∈ words sigma h := by
  sorry

theorem words_length (sigma h : ℕ) (w : Word) (hw : w ∈ words sigma h) :
    w.length = h := by
  sorry

theorem words_add (sigma a b : ℕ) (w : Word) :
    w ∈ words sigma (a+b) ↔
      ∃ u ∈ words sigma a, ∃ v ∈ words sigma b, u ++ v = w := by
  sorry

theorem mem_join (s t : Finset Word) (w : Word) :
    w ∈ join s t ↔ ∃ u ∈ s, ∃ v ∈ t, u ++ v = w := by
  sorry

theorem join_exact (P : Matrix) (hP : Normalized P) (sigma : ℕ)
    (tau : Interval → ℚ) (v : Interval) (hv : 1 < v.2)
    (hl : tau (left v) ≤ tau v) (hr : tau (right v) ≤ tau v) :
    select P v (tau v) (join (target P sigma tau (left v))
      (target P sigma tau (right v))) = target P sigma tau v := by
  sorry

theorem fill_correct (P : Matrix) (hP : Normalized P) (sigma : ℕ)
    (tau : Interval → ℚ) (N : Finset Interval) (hclosed : SplitClosed N)
    (hcoherent : Coherent tau N) (n : ℕ) (v : Interval) (hv : v ∈ N)
    (hpos : 0 < v.2) (hlen : v.2 ≤ n) :
    fill P sigma tau N n v = target P sigma tau v := by
  sorry

theorem all_level_correct (P : Matrix) (hP : Normalized P) (sigma : ℕ)
    (roots : List Interval) (rootDemand : Interval → ℚ) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ r ∈ roots, r.2 = k) (r : Interval) (hr : r ∈ roots) :
    fill P sigma (demand roots rootDemand) (nodes roots) k r =
      select P r (rootDemand r) (words sigma k) := by
  sorry

theorem original_probability_correct (P Q : Matrix) (hQ : Normalized Q)
    (M : ℕ → ℚ) (hPQ : ∀ j a, P j a = M j * Q j a) (sigma : ℕ)
    (roots : List Interval) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ r ∈ roots, r.2 = k) (eps : ℚ)
    (r : Interval) (hr : r ∈ roots) (hM : 0 < mass M r.1 k) (w : Word) :
    w ∈ fill Q sigma (demand roots (fun v => eps / mass M v.1 k)) (nodes roots) k r ↔
      w ∈ words sigma k ∧ eps < score P r.1 w := by
  sorry

theorem maximum_union (scores : List ℚ) (eps : ℚ) (heps : 0 ≤ eps) :
    eps < scores.foldr max 0 ↔ ∃ s ∈ scores, eps < s := by
  sorry

theorem reaches_last {r v : Interval} (h : Reaches r v) :
    v = r ∨ ∃ p, Reaches r p ∧ 1 < p.2 ∧ (v = left p ∨ v = right p) := by
  sorry

theorem demand_lt_iff (roots : List Interval) (d : Interval → ℚ)
    (v : Interval) (hv : v ∈ nodes roots) (x : ℚ) :
    demand roots d v < x ↔ ∃ r ∈ roots, Reaches r v ∧ d r < x := by
  sorry

theorem parents_nonempty (roots : List Interval) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (v : Interval) (hv : v ∈ nodes roots)
    (hlen : v.2 < k) : (parents roots v).Nonempty := by
  sorry

theorem parent_minimum (roots : List Interval) (d : Interval → ℚ) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (v : Interval) (hv : v ∈ nodes roots)
    (hlen : v.2 < k) :
    minimum ((parents roots v).toList.map (demand roots d)) = demand roots d v := by
  sorry

theorem downFill_correct (roots : List Interval) (d : Interval → ℚ) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (n : ℕ) (v : Interval)
    (hv : v ∈ nodes roots) (hready : k ≤ v.2 + n) :
    downFill roots d k n v = demand roots d v := by
  sorry

theorem propagated_probability_correct (P Q : Matrix) (hQ : Normalized Q)
    (M : ℕ → ℚ) (hPQ : ∀ j a, P j a = M j * Q j a) (sigma : ℕ)
    (roots : List Interval) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ r ∈ roots, r.2 = k) (eps : ℚ)
    (r : Interval) (hr : r ∈ roots) (hM : 0 < mass M r.1 k) (w : Word) :
    w ∈ fill Q sigma (downFill roots (fun v => eps / mass M v.1 k) k k)
      (nodes roots) k r ↔ w ∈ words sigma k ∧ eps < score P r.1 w := by
  sorry

theorem unique_evaluation_rank (v : Interval) (a b : ℕ)
    (ha : v.2 = a+1) (hb : v.2 = b+1) : a = b := by
  sorry

theorem node_count_bound (N : Finset Interval) (positions lengths : Finset ℕ)
    (h : N ⊆ positions ×ˢ lengths) : N.card ≤ positions.card * lengths.card := by
  sorry

theorem halving_two_lengths (q h : ℕ) (hh : h = q ∨ h = q+1) :
    (h/2 = q/2 ∨ h/2 = q/2+1) ∧
    (h-h/2 = q/2 ∨ h-h/2 = q/2+1) := by
  sorry

theorem mass_positive (M : ℕ → ℚ) (hM : ∀ i, 0 < M i) (j h : ℕ) :
    0 < mass M j h := by
  sorry

theorem mass_add (M : ℕ → ℚ) (j a b : ℕ) :
    mass M j (a+b) = mass M j a * mass M (j+a) b := by
  sorry

theorem mass_split (M : ℕ → ℚ) (v : Interval) :
    mass M v.1 v.2 = mass M (left v).1 (left v).2 * mass M (right v).1 (right v).2 := by
  sorry

theorem raw_call_threshold (M : ℕ → ℚ) (hM : ∀ i, 0 < M i)
    (W v : Interval) (eps t : ℚ) (ht : RawCall M W eps v t) :
    t = eps * mass M v.1 v.2 / mass M W.1 W.2 := by
  sorry

theorem raw_call_normalized (M : ℕ → ℚ) (hM : ∀ i, 0 < M i)
    (W v : Interval) (eps t : ℚ) (ht : RawCall M W eps v t) :
    t / mass M v.1 v.2 = eps / mass M W.1 W.2 := by
  sorry

theorem ladder_head (k : ℕ) : k ∈ ladder k := by
  sorry

theorem ladder_next (k a : ℕ) (ha : a ∈ ladder k) (hh : 1 < a) :
    (a+1)/2 ∈ ladder k := by
  sorry

theorem mem_spectrumOf (xs : List ℕ) (h : ℕ) :
    h ∈ spectrumOf xs ↔ ∃ a ∈ xs, h = a ∨ h = a-1 := by
  sorry

theorem spectrum_card (k : ℕ) : (spectrum k).card ≤ 2 * (ladder k).length := by
  sorry

theorem spectrum_contains (k : ℕ) : k ∈ spectrum k := by
  sorry

theorem spectrum_children (k h : ℕ) (hm : h ∈ spectrum k) (hh : 1 < h) :
    h/2 ∈ spectrum k ∧ h-h/2 ∈ spectrum k := by
  sorry

theorem reaches_spectrum (k : ℕ) {u v : Interval} (hr : Reaches u v)
    (hu : u.2 ∈ spectrum k) : v.2 ∈ spectrum k := by
  sorry

theorem reaches_bounds {u v : Interval} (hr : Reaches u v) :
    u.1 ≤ v.1 ∧ v.1 + v.2 ≤ u.1 + u.2 := by
  sorry

theorem all_level_node_bound (roots : List Interval) (m k : ℕ) (hk : 0 < k)
    (hlen : ∀ r ∈ roots, r.2 = k)
    (hbound : ∀ r ∈ roots, r.1 + r.2 ≤ m) :
    (nodes roots).card ≤ 2 * m * (ladder k).length := by
  sorry
end ChainedWindowsChallenge
