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

/- Structural facts about the literal midpoint-recursion graph. -/
theorem children_shorter (v : Interval) (hv : 1 < v.2) :
    0 < (left v).2 ∧ (left v).2 < v.2 ∧
    0 < (right v).2 ∧ (right v).2 < v.2 := by
  dsimp [left, right]
  omega

theorem reaches_trans {u v w : Interval} (huv : Reaches u v) (hvw : Reaches v w) :
    Reaches u w := by
  induction huv generalizing w with
  | refl => exact hvw
  | left h _ ih => exact Reaches.left h (ih hvw)
  | right h _ ih => exact Reaches.right h (ih hvw)

theorem reaches_length_le {u v : Interval} (h : Reaches u v) : v.2 ≤ u.2 := by
  induction h with
  | refl => exact le_rfl
  | @left u v hu _ ih =>
      have hc := children_shorter u hu
      exact le_trans ih (le_of_lt hc.2.1)
  | @right u v hu _ ih =>
      have hc := children_shorter u hu
      exact le_trans ih (le_of_lt hc.2.2.2)

theorem reaches_positive {u v : Interval} (h : Reaches u v) (hu : 0 < u.2) :
    0 < v.2 := by
  revert hu
  induction h with
  | refl => exact fun hu => hu
  | @left u v hh _ ih => exact fun _ => ih (children_shorter u hh).1
  | @right u v hh _ ih => exact fun _ => ih (children_shorter u hh).2.2.1

theorem reaches_equal_of_length {u v : Interval} (h : Reaches u v)
    (heq : v.2 = u.2) : v = u := by
  cases h with
  | refl => rfl
  | @left u v hu hv =>
      have h1 := reaches_length_le hv
      have h2 := (children_shorter u hu).2.1
      omega
  | @right u v hu hv =>
      have h1 := reaches_length_le hv
      have h2 := (children_shorter u hu).2.2.2
      omega

theorem descendants_spec (j h : ℕ) (v : Interval) :
    v ∈ descendants j h ↔ Reaches (j,h) v := by
  induction h using Nat.strong_induction_on generalizing j v with
  | ind h ih =>
      rw [descendants]
      split_ifs with hh
      · have hl : h / 2 < h := by omega
        have hr : h - h / 2 < h := by omega
        rw [Finset.mem_insert, Finset.mem_union, ih _ hl, ih _ hr]
        constructor
        · rintro (rfl | hleft | hright)
          · exact Reaches.refl _
          · exact Reaches.left hh hleft
          · exact Reaches.right hh hright
        · intro hv
          cases hv with
          | refl => exact Or.inl rfl
          | left _ hleft => exact Or.inr (Or.inl hleft)
          | right _ hright => exact Or.inr (Or.inr hright)
      · rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact Reaches.refl _
        · intro hv
          cases hv with
          | refl => rfl
          | left hc _ => exact (hh hc).elim
          | right hc _ => exact (hh hc).elim

theorem nodes_spec (roots : List Interval) (v : Interval) :
    v ∈ nodes roots ↔ ∃ r ∈ roots, Reaches r v := by
  classical
  simp [nodes, descendants_spec]

theorem nodes_closed (roots : List Interval) : SplitClosed (nodes roots) := by
  intro v hv hh
  obtain ⟨r, hr, hrv⟩ := (nodes_spec roots v).mp hv
  constructor
  · exact (nodes_spec roots (left v)).mpr
      ⟨r,hr,reaches_trans hrv (Reaches.left hh (Reaches.refl _))⟩
  · exact (nodes_spec roots (right v)).mpr
      ⟨r,hr,reaches_trans hrv (Reaches.right hh (Reaches.refl _))⟩

theorem nodes_positive (roots : List Interval) (hp : ∀ r ∈ roots, 0 < r.2)
    (v : Interval) (hv : v ∈ nodes roots) : 0 < v.2 := by
  obtain ⟨r,hr,h⟩ := (nodes_spec roots v).mp hv
  exact reaches_positive h (hp r hr)

/- Minima and exact unions: the cache stores no context-extraneous word. -/
theorem foldMin_lt_iff (seed x : ℚ) (xs : List ℚ) :
    foldMin seed xs < x ↔ seed < x ∨ ∃ t ∈ xs, t < x := by
  induction xs with
  | nil => simp [foldMin]
  | cons a xs ih =>
      simp only [foldMin, List.foldr_cons, min_lt_iff]
      change (a < x ∨ foldMin seed xs < x) ↔ _
      rw [ih]
      simp only [List.mem_cons]
      aesop

theorem minimum_le_member (xs : List ℚ) (a : ℚ) (ha : a ∈ xs) :
    minimum xs ≤ a := by
  cases xs with
  | nil => simp at ha
  | cons seed xs =>
      change foldMin seed xs ≤ a
      have notlt : ¬ a < foldMin seed xs := by
        intro hn
        have hmem : seed < foldMin seed xs ∨ ∃ t ∈ xs, t < foldMin seed xs := by
          rcases List.mem_cons.mp ha with h | h
          · exact Or.inl (h ▸ hn)
          · exact Or.inr ⟨a,h,hn⟩
        exact (lt_irrefl (foldMin seed xs)) ((foldMin_lt_iff seed (foldMin seed xs) xs).mpr hmem)
      exact le_of_not_gt notlt

theorem minimum_attained (xs : List ℚ) (hne : xs ≠ []) : minimum xs ∈ xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons seed xs =>
      change foldMin seed xs ∈ seed :: xs
      clear hne
      induction xs with
      | nil => simp [foldMin]
      | cons a xs ih =>
          change min a (foldMin seed xs) ∈ seed :: a :: xs
          rcases le_total a (foldMin seed xs) with h | h
          · simp [min_eq_left h]
          · rw [min_eq_right h]
            rcases List.mem_cons.mp ih with heq | hm
            · simp [heq]
            · simp [hm]

theorem minimum_lt_iff (xs : List ℚ) (hne : xs ≠ []) (x : ℚ) :
    minimum xs < x ↔ ∃ t ∈ xs, t < x := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons seed xs =>
      simp only [minimum, foldMin_lt_iff, List.mem_cons]
      aesop

theorem minimum_antitone {xs ys : List ℚ} (hne : xs ≠ [])
    (hsub : ∀ t ∈ xs, t ∈ ys) : minimum ys ≤ minimum xs := by
  exact minimum_le_member ys _ (hsub _ (minimum_attained xs hne))

theorem contexts_nonempty (roots : List Interval) (d : Interval → ℚ)
    (v : Interval) (hv : v ∈ nodes roots) : contexts roots d v ≠ [] := by
  classical
  obtain ⟨r,hr,hreach⟩ := (nodes_spec roots v).mp hv
  have hm : d r ∈ contexts roots d v := by
    simp only [contexts, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨r,⟨hr,hreach⟩,rfl⟩
  intro he
  simpa [he] using hm

theorem demand_coherent (roots : List Interval) (d : Interval → ℚ) :
    Coherent (demand roots d) (nodes roots) := by
  classical
  intro v hv hh
  have hne := contexts_nonempty roots d v hv
  have transport (c : Interval) (hc : Reaches v c) :
      demand roots d c ≤ demand roots d v := by
    apply minimum_antitone hne
    intro t ht
    simp only [contexts, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht ⊢
    obtain ⟨r,⟨hr,hreach⟩,heq⟩ := ht
    exact ⟨r,⟨hr,reaches_trans hreach hc⟩,heq⟩
  exact ⟨transport _ (Reaches.left hh (Reaches.refl _)),
    transport _ (Reaches.right hh (Reaches.refl _))⟩

theorem demand_root (roots : List Interval) (d : Interval → ℚ) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (r : Interval) (hr : r ∈ roots) :
    demand roots d r = d r := by
  classical
  have hv : r ∈ nodes roots := (nodes_spec roots r).mpr ⟨r,hr,Reaches.refl r⟩
  have hne := contexts_nonempty roots d r hv
  apply le_antisymm
  · apply minimum_le_member
    simp only [contexts, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨r,⟨hr,Reaches.refl r⟩,rfl⟩
  · have hm := minimum_attained (contexts roots d r) hne
    simp only [contexts, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
    obtain ⟨s,⟨hs,hreach⟩,heq⟩ := hm
    have hrs : r = s := reaches_equal_of_length hreach ((hk r hr).trans (hk s hs).symm)
    subst s
    exact le_of_eq heq

/- Literal word probabilities and their normalization. -/
theorem score_append (P : Matrix) (j : ℕ) (u v : Word) :
    score P j (u ++ v) = score P j u * score P (j+u.length) v := by
  induction u generalizing j with
  | nil => simp [score]
  | cons a u ih =>
      simp only [List.cons_append, score, ih, List.length_cons]
      simp [mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem score_bounds (P : Matrix) (hP : Normalized P) (j : ℕ) (w : Word) :
    0 ≤ score P j w ∧ score P j w ≤ 1 := by
  induction w generalizing j with
  | nil => norm_num [score]
  | cons a w ih =>
      obtain ⟨hs0,hs1⟩ := ih (j+1)
      obtain ⟨hp0,hp1⟩ := hP j a
      constructor
      · exact mul_nonneg hp0 hs0
      · change P j a * score P (j+1) w ≤ 1
        nlinarith

theorem score_factorization (P Q : Matrix) (M : ℕ → ℚ)
    (hPQ : ∀ j a, P j a = M j * Q j a) (j : ℕ) (w : Word) :
    score P j w = mass M j w.length * score Q j w := by
  induction w generalizing j with
  | nil => simp [score,mass]
  | cons a w ih => simp [score,mass,hPQ,ih,mul_assoc,mul_comm,mul_left_comm]

theorem normalized_threshold (s t M : ℚ) (hM : 0 < M) :
    t < M*s ↔ t/M < s := by
  simpa [mul_comm] using (div_lt_iff₀ hM : t/M < s ↔ t < s*M).symm

theorem minimum_cache_union (P : Matrix) (v : Interval) (seed : ℚ)
    (ts : List ℚ) (s : Finset Word) (w : Word) :
    w ∈ select P v (foldMin seed ts) s ↔
      w ∈ select P v seed s ∨ ∃ t ∈ ts, w ∈ select P v t s := by
  simp only [select,Finset.mem_filter,foldMin_lt_iff]
  aesop

/- Exact finite word universes, then bottom-up evaluation correctness. -/
theorem mem_words_succ (sigma h a : ℕ) (w : Word) :
    a :: w ∈ words sigma (h+1) ↔ a < sigma ∧ w ∈ words sigma h := by
  simp [words]

theorem words_length (sigma h : ℕ) (w : Word) (hw : w ∈ words sigma h) :
    w.length = h := by
  induction h generalizing w with
  | zero => simpa [words] using hw
  | succ h ih =>
      simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
      obtain ⟨a,ha,u,hu,rfl⟩ := hw
      simp [ih u hu]

theorem words_add (sigma a b : ℕ) (w : Word) :
    w ∈ words sigma (a+b) ↔
      ∃ u ∈ words sigma a, ∃ v ∈ words sigma b, u ++ v = w := by
  induction a generalizing w with
  | zero => simp [words]
  | succ a ih =>
      constructor
      · intro hw
        rw [Nat.succ_add] at hw
        simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
        obtain ⟨c,hc,t,ht,rfl⟩ := hw
        obtain ⟨u,hu,v,hv,rfl⟩ := (ih t).mp ht
        exact ⟨c::u,(mem_words_succ sigma a c u).mpr ⟨hc,hu⟩,v,hv,rfl⟩
      · rintro ⟨u,hu,v,hv,rfl⟩
        simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hu
        obtain ⟨c,hc,t,ht,rfl⟩ := hu
        rw [Nat.succ_add]
        exact (mem_words_succ sigma (a+b) c (t++v)).mpr
          ⟨hc,(ih (t++v)).mpr ⟨t,ht,v,hv,rfl⟩⟩

theorem mem_join (s t : Finset Word) (w : Word) :
    w ∈ join s t ↔ ∃ u ∈ s, ∃ v ∈ t, u ++ v = w := by
  simp [join]

theorem join_exact (P : Matrix) (hP : Normalized P) (sigma : ℕ)
    (tau : Interval → ℚ) (v : Interval) (hv : 1 < v.2)
    (hl : tau (left v) ≤ tau v) (hr : tau (right v) ≤ tau v) :
    select P v (tau v) (join (target P sigma tau (left v))
      (target P sigma tau (right v))) = target P sigma tau v := by
  ext w
  simp only [target, select, Finset.mem_filter]
  constructor
  · rintro ⟨hjoin,hw⟩
    obtain ⟨u,hu,z,hz,rfl⟩ := (mem_join _ _ _).mp hjoin
    have hu' := (Finset.mem_filter.mp hu).1
    have hz' := (Finset.mem_filter.mp hz).1
    refine ⟨?_,hw⟩
    have heq : (left v).2 + (right v).2 = v.2 := by dsimp [left,right]; omega
    rw [← heq]
    exact (words_add sigma _ _ _).mpr ⟨u,hu',z,hz',rfl⟩
  · rintro ⟨hw,hscore⟩
    have heq : (left v).2 + (right v).2 = v.2 := by dsimp [left,right]; omega
    rw [← heq] at hw
    obtain ⟨u,hu,z,hz,rfl⟩ := (words_add sigma _ _ _).mp hw
    have huLen := words_length sigma _ u hu
    have happ : score P v.1 (u++z) = score P (left v).1 u * score P (right v).1 z := by
      rw [score_append,huLen]
      rfl
    rw [happ] at hscore
    obtain ⟨hu0,hu1⟩ := score_bounds P hP (left v).1 u
    obtain ⟨hz0,hz1⟩ := score_bounds P hP (right v).1 z
    have hulive : tau (left v) < score P (left v).1 u := by nlinarith
    have hzlive : tau (right v) < score P (right v).1 z := by nlinarith
    refine ⟨(mem_join _ _ _).mpr ⟨u,?_,z,?_,rfl⟩,?_⟩
    · exact Finset.mem_filter.mpr ⟨hu,hulive⟩
    · exact Finset.mem_filter.mpr ⟨hz,hzlive⟩
    · rwa [happ]

theorem fill_correct (P : Matrix) (hP : Normalized P) (sigma : ℕ)
    (tau : Interval → ℚ) (N : Finset Interval) (hclosed : SplitClosed N)
    (hcoherent : Coherent tau N) (n : ℕ) (v : Interval) (hv : v ∈ N)
    (hpos : 0 < v.2) (hlen : v.2 ≤ n) :
    fill P sigma tau N n v = target P sigma tau v := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
      by_cases heq : v.2 = n+1
      · have hstage : v ∈ N ∧ v.2 = n+1 := ⟨hv,heq⟩
        simp only [fill, hstage, ite_true]
        by_cases hone : v.2 = 1
        · simp [step,hone]
        · have hh : 1 < v.2 := by omega
          obtain ⟨hlmem,hrmem⟩ := hclosed v hv hh
          obtain ⟨hl0,hllt,hr0,hrlt⟩ := children_shorter v hh
          obtain ⟨hlt,hrt⟩ := hcoherent v hv hh
          have hlbound : (left v).2 ≤ n := by omega
          have hrbound : (right v).2 ≤ n := by omega
          simp only [step,hone,if_false]
          rw [ih (left v) hlmem hl0 hlbound,ih (right v) hrmem hr0 hrbound]
          exact join_exact P hP sigma tau v hh hlt hrt
      · have hsmall : v.2 ≤ n := by omega
        have hstage : ¬ (v ∈ N ∧ v.2 = n+1) := fun h => heq h.2
        simp only [fill, hstage, ite_false]
        exact ih v hv hpos hsmall

theorem all_level_correct (P : Matrix) (hP : Normalized P) (sigma : ℕ)
    (roots : List Interval) (rootDemand : Interval → ℚ) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ r ∈ roots, r.2 = k) (r : Interval) (hr : r ∈ roots) :
    fill P sigma (demand roots rootDemand) (nodes roots) k r =
      select P r (rootDemand r) (words sigma k) := by
  have hmem : r ∈ nodes roots := (nodes_spec roots r).mpr ⟨r,hr,Reaches.refl r⟩
  have hrlen := hroots r hr
  rw [fill_correct P hP sigma _ _ (nodes_closed roots) (demand_coherent roots rootDemand)
    k r hmem (by omega) (by omega)]
  simp only [target,demand_root roots rootDemand k hroots r hr,hrlen]


theorem original_probability_correct (P Q : Matrix) (hQ : Normalized Q)
    (M : ℕ → ℚ) (hPQ : ∀ j a, P j a = M j * Q j a) (sigma : ℕ)
    (roots : List Interval) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ r ∈ roots, r.2 = k) (eps : ℚ)
    (r : Interval) (hr : r ∈ roots) (hM : 0 < mass M r.1 k) (w : Word) :
    w ∈ fill Q sigma (demand roots (fun v => eps / mass M v.1 k)) (nodes roots) k r ↔
      w ∈ words sigma k ∧ eps < score P r.1 w := by
  rw [all_level_correct Q hQ sigma roots (fun v => eps / mass M v.1 k) k hk hroots r hr]
  simp only [select,Finset.mem_filter]
  constructor
  · rintro ⟨hw,hs⟩
    refine ⟨hw,?_⟩
    rw [score_factorization P Q M hPQ,words_length sigma k w hw]
    exact (normalized_threshold (score Q r.1 w) eps (mass M r.1 k) hM).mpr hs
  · rintro ⟨hw,hs⟩
    refine ⟨hw,?_⟩
    rw [score_factorization P Q M hPQ,words_length sigma k w hw] at hs
    exact (normalized_threshold (score Q r.1 w) eps (mass M r.1 k) hM).mp hs

theorem maximum_union (scores : List ℚ) (eps : ℚ) (heps : 0 ≤ eps) :
    eps < scores.foldr max 0 ↔ ∃ s ∈ scores, eps < s := by
  induction scores with
  | nil => simp [not_lt_of_ge heps]
  | cons a scores ih =>
      simp only [List.foldr_cons,lt_max_iff,ih,List.mem_cons]
      aesop


/- The concrete downward pass gathers already completed parent minima. -/
theorem reaches_last {r v : Interval} (h : Reaches r v) :
    v = r ∨ ∃ p, Reaches r p ∧ 1 < p.2 ∧ (v = left p ∨ v = right p) := by
  induction h with
  | refl => exact Or.inl rfl
  | @left r v hr _ ih =>
      rcases ih with heq | ⟨p,hp,hlen,hedge⟩
      · exact Or.inr ⟨r,Reaches.refl r,hr,Or.inl heq⟩
      · exact Or.inr ⟨p,Reaches.left hr hp,hlen,hedge⟩
  | @right r v hr _ ih =>
      rcases ih with heq | ⟨p,hp,hlen,hedge⟩
      · exact Or.inr ⟨r,Reaches.refl r,hr,Or.inr heq⟩
      · exact Or.inr ⟨p,Reaches.right hr hp,hlen,hedge⟩

theorem demand_lt_iff (roots : List Interval) (d : Interval → ℚ)
    (v : Interval) (hv : v ∈ nodes roots) (x : ℚ) :
    demand roots d v < x ↔ ∃ r ∈ roots, Reaches r v ∧ d r < x := by
  classical
  rw [demand,minimum_lt_iff _ (contexts_nonempty roots d v hv)]
  simp only [contexts,List.mem_map,List.mem_filter,decide_eq_true_eq]
  aesop

theorem parents_nonempty (roots : List Interval) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (v : Interval) (hv : v ∈ nodes roots)
    (hlen : v.2 < k) : (parents roots v).Nonempty := by
  classical
  obtain ⟨r,hr,hreach⟩ := (nodes_spec roots v).mp hv
  rcases reaches_last hreach with heq | ⟨p,hp,hpLen,hedge⟩
  · have hrlen := hk r hr
    have := congrArg Prod.snd heq
    omega
  · refine ⟨p,?_⟩
    exact Finset.mem_filter.mpr ⟨(nodes_spec roots p).mpr ⟨r,hr,hp⟩,hpLen,hedge⟩

theorem parent_minimum (roots : List Interval) (d : Interval → ℚ) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (v : Interval) (hv : v ∈ nodes roots)
    (hlen : v.2 < k) :
    minimum ((parents roots v).toList.map (demand roots d)) = demand roots d v := by
  classical
  have hne : (parents roots v).toList.map (demand roots d) ≠ [] := by
    obtain ⟨p,hp⟩ := parents_nonempty roots k hk v hv hlen
    have hm : demand roots d p ∈ (parents roots v).toList.map (demand roots d) := by
      exact List.mem_map.mpr ⟨p,by simpa using hp,rfl⟩
    intro he
    simpa [he] using hm
  apply eq_of_forall_gt_iff
  intro x
  rw [minimum_lt_iff _ hne,demand_lt_iff roots d v hv x]
  constructor
  · rintro ⟨t,ht,htx⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hp' : p ∈ parents roots v := by simpa using hp
    obtain ⟨hpnode,hplen,hedge⟩ := Finset.mem_filter.mp hp'
    obtain ⟨r,hr,hreach,hrx⟩ := (demand_lt_iff roots d p hpnode x).mp htx
    refine ⟨r,hr,?_,hrx⟩
    rcases hedge with heq | heq
    · rw [heq]
      exact reaches_trans hreach (Reaches.left hplen (Reaches.refl _))
    · rw [heq]
      exact reaches_trans hreach (Reaches.right hplen (Reaches.refl _))
  · rintro ⟨r,hr,hreach,hrx⟩
    rcases reaches_last hreach with heq | ⟨p,hp,hplen,hedge⟩
    · have hrlen := hk r hr
      have := congrArg Prod.snd heq
      omega
    · have hpnode : p ∈ nodes roots := (nodes_spec roots p).mpr ⟨r,hr,hp⟩
      have hpmem : p ∈ parents roots v := Finset.mem_filter.mpr ⟨hpnode,hplen,hedge⟩
      refine ⟨demand roots d p,List.mem_map.mpr ⟨p,by simpa using hpmem,rfl⟩,?_⟩
      exact (demand_lt_iff roots d p hpnode x).mpr ⟨r,hr,hp,hrx⟩

theorem downFill_correct (roots : List Interval) (d : Interval → ℚ) (k : ℕ)
    (hk : ∀ r ∈ roots, r.2 = k) (n : ℕ) (v : Interval)
    (hv : v ∈ nodes roots) (hready : k ≤ v.2 + n) :
    downFill roots d k n v = demand roots d v := by
  classical
  induction n generalizing v with
  | zero =>
      obtain ⟨r,hr,hreach⟩ := (nodes_spec roots v).mp hv
      have hle := reaches_length_le hreach
      have hrlen := hk r hr
      have heq : v.2 = r.2 := by omega
      have heqv := reaches_equal_of_length hreach heq
      subst v
      simp only [downFill,hrlen,ite_true]
      exact (demand_root roots d k hk r hr).symm
  | succ n ih =>
      by_cases hearly : k ≤ v.2+n
      · have hstage : ¬ (v ∈ nodes roots ∧ v.2 + (n+1) = k) := by omega
        simp only [downFill, hstage, ite_false]
        exact ih v hv hearly
      · have hstage : v.2+(n+1)=k := by omega
        have hlen : v.2<k := by omega
        have hstep : v ∈ nodes roots ∧ v.2 + (n+1) = k := ⟨hv,hstage⟩
        simp only [downFill, hstep, ite_true]
        have hmap : (parents roots v).toList.map (downFill roots d k n) =
            (parents roots v).toList.map (demand roots d) := by
          apply List.map_congr_left
          intro p hp
          have hpmem : p ∈ parents roots v := by simpa using hp
          obtain ⟨hpnode,hplen,hedge⟩ := Finset.mem_filter.mp hpmem
          have hpgt : v.2 < p.2 := by
            rcases hedge with heq | heq
            · rw [heq]
              exact (children_shorter p hplen).2.1
            · rw [heq]
              exact (children_shorter p hplen).2.2.2
          exact ih p hpnode (by omega)
        rw [hmap]
        exact parent_minimum roots d k hk v hv hlen

theorem propagated_probability_correct (P Q : Matrix) (hQ : Normalized Q)
    (M : ℕ → ℚ) (hPQ : ∀ j a, P j a = M j * Q j a) (sigma : ℕ)
    (roots : List Interval) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ r ∈ roots, r.2 = k) (eps : ℚ)
    (r : Interval) (hr : r ∈ roots) (hM : 0 < mass M r.1 k) (w : Word) :
    w ∈ fill Q sigma (downFill roots (fun v => eps / mass M v.1 k) k k)
      (nodes roots) k r ↔ w ∈ words sigma k ∧ eps < score P r.1 w := by
  let d : Interval → ℚ := fun v => eps / mass M v.1 k
  let tau : Interval → ℚ := downFill roots d k k
  have hcoh : Coherent tau (nodes roots) := by
    intro v hv hh
    obtain ⟨hl,hright⟩ := nodes_closed roots v hv hh
    dsimp [tau]
    rw [downFill_correct roots d k hroots k v hv (by omega),
      downFill_correct roots d k hroots k (left v) hl (by omega),
      downFill_correct roots d k hroots k (right v) hright (by omega)]
    exact demand_coherent roots d v hv hh
  have hmem : r ∈ nodes roots := (nodes_spec roots r).mpr ⟨r,hr,Reaches.refl r⟩
  have hrlen := hroots r hr
  change w ∈ fill Q sigma tau (nodes roots) k r ↔ _
  rw [fill_correct Q hQ sigma tau (nodes roots) (nodes_closed roots) hcoh k r hmem
    (by omega) (by omega)]
  have hroot : tau r = eps / mass M r.1 k := by
    dsimp [tau]
    rw [downFill_correct roots d k hroots k r hmem (by omega),
      demand_root roots d k hroots r hr]
  simp only [target,select,Finset.mem_filter,hroot,hrlen]
  constructor
  · rintro ⟨hw,hs⟩
    refine ⟨hw,?_⟩
    rw [score_factorization P Q M hPQ,words_length sigma k w hw]
    exact (normalized_threshold (score Q r.1 w) eps (mass M r.1 k) hM).mpr hs
  · rintro ⟨hw,hs⟩
    refine ⟨hw,?_⟩
    rw [score_factorization P Q M hPQ,words_length sigma k w hw] at hs
    exact (normalized_threshold (score Q r.1 w) eps (mass M r.1 k) hM).mp hs

/- A node belongs to one length bucket, so it has one evaluation site. -/
theorem unique_evaluation_rank (v : Interval) (a b : ℕ)
    (ha : v.2 = a+1) (hb : v.2 = b+1) : a = b := by omega

theorem node_count_bound (N : Finset Interval) (positions lengths : Finset ℕ)
    (h : N ⊆ positions ×ˢ lengths) : N.card ≤ positions.card * lengths.card := by
  simpa using Finset.card_le_card h

theorem halving_two_lengths (q h : ℕ) (hh : h = q ∨ h = q+1) :
    (h/2 = q/2 ∨ h/2 = q/2+1) ∧
    (h-h/2 = q/2 ∨ h-h/2 = q/2+1) := by omega


/- The raw divide-and-conquer thresholds telescope exactly. -/
theorem mass_positive (M : ℕ → ℚ) (hM : ∀ i, 0 < M i) (j h : ℕ) :
    0 < mass M j h := by
  induction h generalizing j with
  | zero => norm_num [mass]
  | succ h ih => exact mul_pos (hM j) (ih (j+1))

theorem mass_add (M : ℕ → ℚ) (j a b : ℕ) :
    mass M j (a+b) = mass M j a * mass M (j+a) b := by
  induction a generalizing j with
  | zero => simp [mass]
  | succ a ih =>
      simp only [Nat.succ_add,mass,ih]
      simp [mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem mass_split (M : ℕ → ℚ) (v : Interval) :
    mass M v.1 v.2 = mass M (left v).1 (left v).2 * mass M (right v).1 (right v).2 := by
  have heq : v.2 = v.2/2 + (v.2-v.2/2) := by omega
  conv_lhs => rw [heq]
  exact mass_add M v.1 (v.2/2) (v.2-v.2/2)

theorem raw_call_threshold (M : ℕ → ℚ) (hM : ∀ i, 0 < M i)
    (W v : Interval) (eps t : ℚ) (ht : RawCall M W eps v t) :
    t = eps * mass M v.1 v.2 / mass M W.1 W.2 := by
  have hW : mass M W.1 W.2 ≠ 0 := ne_of_gt (mass_positive M hM W.1 W.2)
  induction ht with
  | root => field_simp [hW]
  | @left v t ht hv ih =>
      rw [ih,mass_split M v]
      have hR : mass M (right v).1 (right v).2 ≠ 0 :=
        ne_of_gt (mass_positive M hM _ _)
      field_simp [hW,hR]
      <;> ring
  | @right v t ht hv ih =>
      rw [ih,mass_split M v]
      have hL : mass M (left v).1 (left v).2 ≠ 0 :=
        ne_of_gt (mass_positive M hM _ _)
      field_simp [hW,hL]
      <;> ring

theorem raw_call_normalized (M : ℕ → ℚ) (hM : ∀ i, 0 < M i)
    (W v : Interval) (eps t : ℚ) (ht : RawCall M W eps v t) :
    t / mass M v.1 v.2 = eps / mass M W.1 W.2 := by
  rw [raw_call_threshold M hM W v eps t ht]
  have hI : mass M v.1 v.2 ≠ 0 := ne_of_gt (mass_positive M hM _ _)
  have hW : mass M W.1 W.2 ≠ 0 := ne_of_gt (mass_positive M hM _ _)
  field_simp [hI,hW]
  <;> ring

/- A finite logarithmic-height spectrum contains every reachable length. -/
theorem ladder_head (k : ℕ) : k ∈ ladder k := by
  rw [ladder]
  split_ifs <;> simp

theorem ladder_next (k a : ℕ) (ha : a ∈ ladder k) (hh : 1 < a) :
    (a+1)/2 ∈ ladder k := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
      rw [ladder] at ha ⊢
      by_cases hk : 1 < k
      · simp only [dif_pos hk] at ha ⊢
        rcases List.mem_cons.mp ha with heq | htail
        · subst a
          exact List.mem_cons_of_mem _ (ladder_head ((k+1)/2))
        · have hsmall : (k+1)/2 < k := by omega
          exact List.mem_cons_of_mem _ (ih _ hsmall a htail hh)
      · simp only [dif_neg hk, List.mem_singleton] at ha
        subst a
        omega

theorem mem_spectrumOf (xs : List ℕ) (h : ℕ) :
    h ∈ spectrumOf xs ↔ ∃ a ∈ xs, h = a ∨ h = a-1 := by
  induction xs with
  | nil => simp [spectrumOf]
  | cons a xs ih =>
      simp only [spectrumOf,Finset.mem_insert,ih,List.mem_cons]
      aesop

theorem spectrum_card (k : ℕ) : (spectrum k).card ≤ 2 * (ladder k).length := by
  have hbound (xs : List ℕ) : (spectrumOf xs).card ≤ 2 * xs.length := by
    induction xs with
    | nil => simp [spectrumOf]
    | cons a xs ih =>
        have h1 := Finset.card_insert_le a (insert (a-1) (spectrumOf xs))
        have h2 := Finset.card_insert_le (a-1) (spectrumOf xs)
        simp only [spectrumOf,List.length_cons]
        omega
  exact hbound (ladder k)

theorem spectrum_contains (k : ℕ) : k ∈ spectrum k := by
  exact (mem_spectrumOf (ladder k) k).mpr ⟨k,ladder_head k,Or.inl rfl⟩

theorem spectrum_children (k h : ℕ) (hm : h ∈ spectrum k) (hh : 1 < h) :
    h/2 ∈ spectrum k ∧ h-h/2 ∈ spectrum k := by
  obtain ⟨a,ha,heq⟩ := (mem_spectrumOf (ladder k) h).mp hm
  have ha1 : 1 < a := by omega
  have hnext := ladder_next k a ha ha1
  constructor
  · apply (mem_spectrumOf (ladder k) (h/2)).mpr
    exact ⟨(a+1)/2,hnext,by omega⟩
  · apply (mem_spectrumOf (ladder k) (h-h/2)).mpr
    exact ⟨(a+1)/2,hnext,by omega⟩

theorem reaches_spectrum (k : ℕ) {u v : Interval} (hr : Reaches u v)
    (hu : u.2 ∈ spectrum k) : v.2 ∈ spectrum k := by
  revert hu
  induction hr with
  | refl => exact fun hu => hu
  | @left u v hh _ ih =>
      intro hu
      exact ih (spectrum_children k u.2 hu hh).1
  | @right u v hh _ ih =>
      intro hu
      exact ih (spectrum_children k u.2 hu hh).2

theorem reaches_bounds {u v : Interval} (hr : Reaches u v) :
    u.1 ≤ v.1 ∧ v.1 + v.2 ≤ u.1 + u.2 := by
  induction hr with
  | refl => exact ⟨le_rfl,le_rfl⟩
  | @left u v hh _ ih =>
      dsimp [left] at ih
      constructor <;> omega
  | @right u v hh _ ih =>
      dsimp [right] at ih
      constructor <;> omega

theorem all_level_node_bound (roots : List Interval) (m k : ℕ) (hk : 0 < k)
    (hlen : ∀ r ∈ roots, r.2 = k)
    (hbound : ∀ r ∈ roots, r.1 + r.2 ≤ m) :
    (nodes roots).card ≤ 2 * m * (ladder k).length := by
  have hsub : nodes roots ⊆ Finset.range m ×ˢ spectrum k := by
    intro v hv
    obtain ⟨r,hr,hreach⟩ := (nodes_spec roots v).mp hv
    have hrl := hlen r hr
    have hp : 0 < v.2 := reaches_positive hreach (by omega)
    have hb := (reaches_bounds hreach).2
    have he := hbound r hr
    have hvstart : v.1 < m := by omega
    have hvlen : v.2 ∈ spectrum k := reaches_spectrum k hreach (by
      rw [hrl]
      exact spectrum_contains k)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hvstart,hvlen⟩
  have hcount := node_count_bound (nodes roots) (Finset.range m) (spectrum k) hsub
  simp only [Finset.card_range] at hcount
  have hs := spectrum_card k
  calc
    (nodes roots).card ≤ m * (spectrum k).card := hcount
    _ ≤ m * (2 * (ladder k).length) := Nat.mul_le_mul_left m hs
    _ = 2 * m * (ladder k).length := by ring

end ChainedWindowsChallenge
