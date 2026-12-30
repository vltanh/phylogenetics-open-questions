module

public import LinkedParsimony.Interface

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimonyChallenge
open scoped BigOperators

variable {A B I : Type*}

theorem minimum_le [Fintype A] [Nonempty A] (f : A → ℚ) (a : A) :
    minimum f ≤ f a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

theorem minimum_attained [Fintype A] [Nonempty A] (f : A → ℚ) :
    ∃ a, f a = minimum f := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f))
  exact ⟨a, ha⟩

theorem le_minimum [Fintype A] [Nonempty A] (f : A → ℚ) (z : ℚ)
    (h : ∀ a, z ≤ f a) : z ≤ minimum f := by
  obtain ⟨a, ha⟩ := minimum_attained f
  rw [← ha]
  exact h a

theorem minimum_congr [Fintype A] [Nonempty A] (f g : A → ℚ)
    (h : ∀ a, f a = g a) : minimum f = minimum g := by
  congr 1
  exact funext h

theorem minimum_add [Fintype A] [Nonempty A] (f : A → ℚ) (z : ℚ) :
    minimum (fun a => f a + z) = minimum f + z := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := minimum_attained f
    have h := minimum_le (fun a => f a + z) a
    simpa [ha] using h
  · apply le_minimum
    intro a
    exact add_le_add_left (minimum_le f a) z

theorem minimum_bool (f : Bool → ℚ) :
    minimum f = min (f false) (f true) := by
  apply le_antisymm
  · exact le_min (minimum_le f false) (minimum_le f true)
  · apply le_minimum
    intro a
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem minimum_pair [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → ℚ) :
    minimum (fun p : A × B => f p.1 p.2) = minimum (fun a => minimum (f a)) := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := minimum_attained (fun a => minimum (f a))
    obtain ⟨b, hb⟩ := minimum_attained (f a)
    have h := minimum_le (fun p : A × B => f p.1 p.2) (a, b)
    simpa [hb, ha] using h
  · apply le_minimum
    intro p
    exact (minimum_le (fun a => minimum (f a)) p.1).trans (minimum_le (f p.1) p.2)

theorem minimum_sum [Fintype I] [Fintype A] [Nonempty A]
    (f : I → A → ℚ) :
    minimum (fun x : I → A => ∑ i, f i (x i)) = ∑ i, minimum (f i) := by
  classical
  apply le_antisymm
  · choose a ha using fun i => minimum_attained (f i)
    have h := minimum_le (fun x : I → A => ∑ i, f i (x i)) a
    have hs : (∑ i, f i (a i)) = ∑ i, minimum (f i) :=
      Finset.sum_congr rfl (fun i _ => ha i)
    exact hs ▸ h
  · apply le_minimum
    intro x
    exact Finset.sum_le_sum (fun i _ => minimum_le (f i) (x i))

/-- Eliminate every ancestral state, retaining the complete switching history. -/
theorem column_elimination [Fintype I] [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : I → B → A → ℚ)
    (penalty : (I → B) → ℚ) :
    minimum (fun p : (I → B) × (I → A) =>
      (∑ i, f i (p.1 i) (p.2 i)) + penalty p.1) =
    minimum (fun s : I → B => (∑ i, minimum (f i (s i))) + penalty s) := by
  rw [minimum_pair (fun (s : I → B) (x : I → A) => (∑ i, f i (s i) (x i)) + penalty s)]
  apply minimum_congr
  intro s
  rw [minimum_add, minimum_sum]

/-- All topology choices and all their feasible finite histories are optimized. -/
theorem finite_global_optimum [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (score : A → B → ℚ) :
    ∃ a b, score a b = minimum (fun x => minimum (score x)) ∧
      ∀ a' b', score a b ≤ score a' b' := by
  obtain ⟨a, ha⟩ := minimum_attained (fun x => minimum (score x))
  obtain ⟨b, hb⟩ := minimum_attained (score a)
  refine ⟨a, b, hb.trans ha, ?_⟩
  intro a' b'
  rw [hb, ha]
  exact (minimum_le (fun x => minimum (score x)) a').trans (minimum_le (score a') b')

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge
set_option maxHeartbeats 1200000

/-- A sequence of two-state transforms equals the dense min-plus product. -/
theorem transform_exact (cs : List CoordinateCost) (f : Cube cs.length → ℚ)
    (y : Cube cs.length) :
    transform cs f y = minimum (fun x => f x + kernel cs x y) := by
  induction cs with
  | nil =>
      apply le_antisymm
      · apply le_minimum
        intro x
        cases x
        simp [transform, kernel]
      · simpa [transform, kernel] using
          (minimum_le (fun x : Cube [].length => f x + kernel [] x y) ())
  | cons c cs ih =>
      rcases y with ⟨b, y⟩
      have h (a : Bool) :
          c a b + transform cs (fun x => f (a, x)) y =
          minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y)) := by
        rw [ih]
        calc
          c a b + minimum (fun x => f (a, x) + kernel cs x y) =
              minimum (fun x => (f (a, x) + kernel cs x y) + c a b) := by
                rw [minimum_add]
                ring
          _ = minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y)) := by
            apply minimum_congr
            intro x
            simp only [kernel]
            ring
      calc
        transform (c :: cs) f (b, y) =
            min (minimum (fun x => f (false, x) + kernel (c :: cs) (false, x) (b, y)))
                (minimum (fun x => f (true, x) + kernel (c :: cs) (true, x) (b, y))) := by
          exact congrArg₂ min (h false) (h true)
        _ = minimum (fun a =>
            minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y))) :=
          (minimum_bool (fun a : Bool =>
            minimum (fun x : Cube cs.length => f (a, x) + kernel (c :: cs) (a, x) (b, y)))).symm
        _ = minimum (fun x => f x + kernel (c :: cs) x (b, y)) :=
          (minimum_pair (fun (a : Bool) (x : Cube cs.length) =>
            f (a, x) + kernel (c :: cs) (a, x) (b, y))).symm

theorem transform_work_exact (r : ℕ) : transformWork r = r * 2 ^ r := by
  induction r with
  | zero => simp [transformWork]
  | succ r ih =>
      simp only [transformWork, ih, Nat.pow_succ]
      ring

theorem fast_step_exact (cs : List CoordinateCost)
    (f e : Cube cs.length → ℚ) (x : Cube cs.length) :
    transform cs f x + e x =
      minimum (fun y => f y + kernel cs y x) + e x := by
  rw [transform_exact]

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge

variable {S : Type*}

theorem forward_le_trace [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) (h : HasTrace initial ts x z) :
    forward initial ts x ≤ z := by
  induction ts generalizing x z with
  | nil => simpa only [HasTrace, forward] using h.ge
  | cons t ts ih =>
      rcases h with ⟨y, w, hw, rfl⟩
      change minimum (fun y => forward initial ts y + t.transition y x) +
        t.emission x ≤ w + t.transition y x + t.emission x
      apply add_le_add_left
      exact (minimum_le _ y).trans (add_le_add_left (ih y w hw) _)

theorem forward_attained [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) (x : S) :
    HasTrace initial ts x (forward initial ts x) := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨y, hy⟩ := minimum_attained
        (fun y => forward initial ts y + t.transition y x)
      refine ⟨y, forward initial ts y, ih y, ?_⟩
      change minimum (fun y => forward initial ts y + t.transition y x) +
        t.emission x = forward initial ts y + t.transition y x + t.emission x
      rw [hy]

theorem forward_characterization [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) :
    forward initial ts x = z ↔
      HasTrace initial ts x z ∧
      ∀ w, HasTrace initial ts x w → z ≤ w := by
  constructor
  · intro h
    subst z
    exact ⟨forward_attained initial ts x, fun w hw => forward_le_trace initial ts x w hw⟩
  · rintro ⟨hz, hmin⟩
    exact le_antisymm (forward_le_trace initial ts x z hz)
      (hmin _ (forward_attained initial ts x))

theorem all_histories_optimum [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) :
    ∃ x, HasTrace initial ts x (minimum (forward initial ts)) ∧
      ∀ y z, HasTrace initial ts y z → minimum (forward initial ts) ≤ z := by
  obtain ⟨x, hx⟩ := minimum_attained (forward initial ts)
  refine ⟨x, ?_, ?_⟩
  · rw [← hx]
    exact forward_attained initial ts x
  · intro y z hz
    exact (minimum_le _ y).trans (forward_le_trace initial ts y z hz)

theorem trace_lower_bound (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) :
    emissionBound a b ts ≤ z := by
  revert hb ht hz
  induction ts generalizing x z with
  | nil =>
      intro hb ht hz
      change z = initial x at hz
      simpa [emissionBound, hz] using ha x
  | cons t ts ih =>
      intro hb ht hz
      rcases hz with ⟨y, w, hw, rfl⟩
      have hprev := ih y w
        (fun u hu => hb u (List.mem_cons_of_mem t hu))
        (fun u hu => ht u (List.mem_cons_of_mem t hu)) hw
      have hem := hb t (List.mem_cons_self) x
      have htrans := ht t (List.mem_cons_self) y x
      simp only [emissionBound]
      linarith

theorem safe_pruning (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (incumbent : ℚ) (hcut : incumbent < emissionBound a b ts)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) : incumbent < z := by
  exact hcut.trans_le (trace_lower_bound initial ts a b ha hb ht x z hz)

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge

/-- Every selected predecessor chain reaches the root, without suppressing vertices. -/
theorem selected_parent_reaches_root (p : ℕ → ℕ)
    (hp : ∀ n, 0 < n → p n < n) (n : ℕ) :
    Relation.ReflTransGen (parentEdge p) n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n
        exact Relation.ReflTransGen.refl
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hstep : parentEdge p n (p n) := ⟨hnpos, rfl⟩
        exact (Relation.ReflTransGen.single hstep).trans (ih (p n) (hp n hnpos))

/-- The vertex formula from the binary network's incoming/outgoing degree identity. -/
theorem binary_vertex_count (n r t : ℕ)
    (degree_balance : n + 2 * r + t = 2 + r + 2 * t) :
    n + r + t + 1 = 2 * n + 2 * r - 1 := by
  omega

theorem direct_le_walk {A : Type*} (c : A → A → ℚ) (hc : Triangle c)
    (a b : A) (xs : List A) : c a b ≤ walkCost c a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons x xs ih =>
      have htri := hc a x b
      have htail := ih x
      simp only [List.cons_append, walkCost]
      linarith

/-- Universal dominance under subdivision is exactly the directed triangle law. -/
theorem subdivision_iff_triangle {A : Type*} (c : A → A → ℚ) :
    (∀ a b xs, c a b ≤ walkCost c a (xs ++ [b])) ↔ Triangle c := by
  constructor
  · intro h a b d
    have htwo := h a d [b]
    simpa [walkCost] using htwo
  · intro h a b xs
    exact direct_le_walk c h a b xs

theorem nonmetric_subdivision_counterexample :
    badCost 0 1 = 3 ∧ walkCost badCost 0 [2, 1] = 2 ∧ ¬Triangle badCost := by
  refine ⟨by norm_num [badCost], by norm_num [walkCost, badCost], ?_⟩
  intro h
  have hbad := h 0 2 1
  norm_num [badCost] at hbad

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge

variable {A : Type*}

theorem message_le_cost [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) (hz : HasTreeCost t incoming a z) :
    message t incoming a ≤ z := by
  induction t generalizing incoming a z with
  | fixed b =>
      change z = incoming a b at hz
      simpa only [message] using hz.ge
  | free =>
      rcases hz with ⟨b, rfl⟩
      exact minimum_le (incoming a) b
  | unary c t ih =>
      rcases hz with ⟨b, w, hw, rfl⟩
      exact (minimum_le (fun b => incoming a b + message t c b) b).trans
        (add_le_add_right (ih c b w hw) _)
  | fork c₁ t₁ c₂ t₂ ih₁ ih₂ =>
      rcases hz with ⟨b, w₁, w₂, hw₁, hw₂, rfl⟩
      exact (minimum_le
        (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b) b).trans
        (add_le_add (add_le_add_right (ih₁ c₁ b w₁ hw₁) _) (ih₂ c₂ b w₂ hw₂))

theorem message_attained [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ) (a : A) :
    HasTreeCost t incoming a (message t incoming a) := by
  induction t generalizing incoming a with
  | fixed b => rfl
  | free =>
      obtain ⟨b, hb⟩ := minimum_attained (incoming a)
      exact ⟨b, hb.symm⟩
  | unary c t ih =>
      obtain ⟨b, hb⟩ := minimum_attained (fun b => incoming a b + message t c b)
      exact ⟨b, message t c b, ih c b, hb.symm⟩
  | fork c₁ t₁ c₂ t₂ ih₁ ih₂ =>
      obtain ⟨b, hb⟩ := minimum_attained
        (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b)
      exact ⟨b, message t₁ c₁ b, message t₂ c₂ b, ih₁ c₁ b, ih₂ c₂ b, hb.symm⟩

theorem message_characterization [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) :
    message t incoming a = z ↔
      HasTreeCost t incoming a z ∧
      ∀ w, HasTreeCost t incoming a w → z ≤ w := by
  constructor
  · intro h
    subst z
    exact ⟨message_attained t incoming a, fun w hw => message_le_cost t incoming a w hw⟩
  · rintro ⟨hz, hmin⟩
    exact le_antisymm (message_le_cost t incoming a z hz)
      (hmin _ (message_attained t incoming a))

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge

variable {A : Type*}

theorem walkCost_nonnegative (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b)
    (a : A) (xs : List A) : 0 ≤ walkCost c a xs := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons b xs ih => exact add_nonneg (hc a b) (ih b)

theorem walkCost_split (c : A → A → ℚ) (a b : A) (xs ys : List A) :
    walkCost c a (xs ++ b :: ys) =
      walkCost c a (xs ++ [b]) + walkCost c b ys := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons x xs ih => simp only [List.cons_append, walkCost, ih, add_assoc]

/-- Delete cycles while preserving both endpoints and not increasing mutation cost. -/
theorem simple_walk_replacement (c : A → A → ℚ)
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, (a :: ys).Nodup ∧
      (∀ z ∈ ys, z ∈ xs) ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  classical
  have main : ∀ n : ℕ, ∀ xs : List A, xs.length = n → ∀ a : A,
      ∃ ys, (a :: ys).Nodup ∧
        (∀ z ∈ ys, z ∈ xs) ∧
        (a :: ys).getLast? = (a :: xs).getLast? ∧
        walkCost c a ys ≤ walkCost c a xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro xs hlen a
        by_cases ha : a ∈ xs
        · obtain ⟨left, right, hx⟩ := List.mem_iff_append.mp ha
          subst xs
          have hshort : right.length < n := by
            simp only [List.length_append, List.length_cons] at hlen
            omega
          obtain ⟨ys, hnd, hsub, hend, hcost⟩ := ih right.length hshort right rfl a
          refine ⟨ys, hnd, ?_, ?_, ?_⟩
          · intro z hz
            have hr := hsub z hz
            simp only [List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr hr)
          · have hfull : (a :: (left ++ a :: right)).getLast? =
                (a :: right).getLast? := by
              simpa only [List.cons_append] using
                List.getLast?_append_cons (a :: left) a right
            exact hend.trans hfull.symm
          · rw [walkCost_split]
            have hcycle := walkCost_nonnegative c hc a (left ++ [a])
            linarith
        · cases xs with
          | nil => exact ⟨[], by simp, by simp, rfl, le_rfl⟩
          | cons b tail =>
              have hshort : tail.length < n := by
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨ys, hnd, hsub, hend, hcost⟩ :=
                ih tail.length hshort tail rfl b
              have hsub' : ∀ z ∈ b :: ys, z ∈ b :: tail := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem b (hsub z hz)
              refine ⟨b :: ys, ?_, hsub', ?_, ?_⟩
              · exact List.nodup_cons.mpr ⟨fun hmem => ha (hsub' a hmem), hnd⟩
              · simpa only [List.getLast?_cons_cons] using hend
              · simpa only [walkCost] using add_le_add_right hcost (c a b)
  exact main xs.length xs rfl a

/-- Arbitrarily long mutation histories reduce to at most q-1 edges. -/
theorem bounded_subdivision (c : A → A → ℚ) [Fintype A]
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, ys.length + 1 ≤ Fintype.card A ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  obtain ⟨ys, hnd, _, hend, hcost⟩ := simple_walk_replacement c hc a xs
  refine ⟨ys, ?_, hend, hcost⟩
  exact hnd.length_le_card

theorem constant_padding_zero (c : A → A → ℚ) (hc : ∀ a, c a a = 0)
    (a : A) (k : ℕ) : walkCost c a (List.replicate k a) = 0 := by
  induction k with
  | zero => simp [walkCost]
  | succ k ih => simp only [List.replicate_succ, walkCost, hc, ih, zero_add]

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge

variable {A : Type*}

lemma bit_exact {r : ℕ} (cs : List CoordinateCost) (h : cs.length = r)
    (f : Cube r → ℚ) (x : Cube r) :
    bitStep cs h f x = minimum (fun y => f y + bitFee cs h y x) := by
  subst r
  exact transform_exact cs f x

/-- `thm:joint` Linked optimization with literal switched tree labellings at every site. -/
theorem linked_optimum [Fintype A] [Nonempty A] {r : ℕ} (a : A)
    (first : Cube r → Tree A) (sites : List (LinkedSite A r)) :
    ∃ x, realized a first sites x (minimum (linkedValue a first sites)) ∧
      ∀ y z, realized a first sites y z → minimum (linkedValue a first sites) ≤ z := by
  have h (x : Cube r) : realized a first sites x (linkedValue a first sites x) ∧
      ∀ z, realized a first sites x z → linkedValue a first sites x ≤ z := by
    induction sites generalizing x with
    | nil => exact (message_characterization (first x) (fun _ _ => 0) a _).mp rfl
    | cons u us ih =>
      let K := bitFee u.costs u.arity
      let v := linkedValue a first us
      let D (y) := v y + K y x
      let w := message (u.trees x) (fun _ _ => 0) a
      obtain ⟨i,m⟩ := (message_characterization (u.trees x) (fun _ _ => 0) a w).mp rfl
      have eq : linkedValue a first (u :: us) x = minimum D + w := by
        rw [linkedValue,bit_exact]
      rw [eq]
      constructor
      · obtain ⟨y,e⟩ := minimum_attained D
        exact ⟨y,v y,w,(ih y).1,i,congrArg (· + w) e.symm⟩
      intro z R
      rw [realized] at R
      obtain ⟨y,p,c,b,t,rfl⟩ := R
      exact add_le_add ((minimum_le D y).trans (add_le_add (ih y |>.2 p b) le_rfl)) (m _ t)
  obtain ⟨x,e⟩ := minimum_attained (linkedValue a first sites)
  exact ⟨x,e ▸ (h x).1,fun y z k => (minimum_le _ y).trans ((h y).2 _ k)⟩

end LinkedParsimonyChallenge

namespace LinkedParsimonyChallenge

variable {A : Type*}

lemma endpoint_last (a : A) (xs : List A) :
    (a :: xs).getLast? = some (endpoint a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact List.getLast?_cons_cons.trans (ih b)

lemma endpoint_join (a : A) (xs ys : List A) :
    endpoint a (xs ++ ys) = endpoint (endpoint a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact ih b

lemma walk_join (c : A → A → ℚ) (a : A) (xs ys : List A) :
    walkCost c a (xs ++ ys) = walkCost c a xs + walkCost c (endpoint a xs) ys := by
  induction xs generalizing a with
  | nil => simp [walkCost,endpoint]
  | cons b xs ih => simp only [List.cons_append,walkCost,endpoint,ih,add_assoc]

lemma shorter_blocks [Fintype A] (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b) (k : ℕ)
    (a : A) (xs : List A) (p : k * Fintype.card A ≤ xs.length) :
    ∃ ds : List ℕ, ds.length = k ∧ (∀ d ∈ ds, d ∈ Finset.Icc 1 (Fintype.card A)) ∧
      ∀ es : List ℕ, es.Sublist ds → ∃ ys : List A, ys.length + es.sum = xs.length ∧
        endpoint a ys = endpoint a xs ∧ walkCost c a ys ≤ walkCost c a xs := by
  induction k generalizing a xs with
  | zero =>
    refine ⟨[],rfl,by simp,fun es h => ?_⟩
    obtain rfl := List.sublist_nil.mp h
    exact ⟨xs,by simp,rfl,le_rfl⟩
  | succ k ih =>
    let q := Fintype.card A
    rw [Nat.succ_mul] at p
    have l : q ≤ xs.length := by unfold q; omega
    let u := xs.take q
    let v := xs.drop q
    have m : u.length = q := by rw [List.length_take,min_eq_left l]
    have n : u ++ v = xs := List.take_append_drop _ _
    have h : k * Fintype.card A ≤ v.length := by rw [List.length_drop];unfold q;omega
    obtain ⟨y,j,e,w⟩ := bounded_subdivision c hc a u
    rw [endpoint_last,endpoint_last,Option.some.injEq] at e
    let d := q - y.length
    have f : y.length + d = q := by unfold d q;omega
    obtain ⟨ds,r,t,z⟩ := ih (endpoint a u) v h
    refine ⟨d :: ds,by simp [r],?_,fun es i => ?_⟩
    · intro g b
      rcases List.mem_cons.mp b with rfl|b
      · rw [Finset.mem_Icc]
        unfold d q
        omega
      exact t g b
    rw [← n]
    rcases List.sublist_cons_iff.mp i with i'|⟨ws,wsEq,sm⟩
    · obtain ⟨v',o,b,cost⟩ := z es i'
      exact ⟨u ++ v',by simp only [List.length_append];omega,
        by rw [endpoint_join,endpoint_join,b],by rw [walk_join,walk_join];gcongr⟩
    subst es
    obtain ⟨v',o,b,cost⟩ := z ws sm
    exact ⟨y ++ v',by simp only [List.length_append,List.sum_cons];omega,
      by rw [endpoint_join,endpoint_join,e,b],by rw [walk_join,walk_join,e];exact add_le_add w cost⟩

lemma removable_sum (q P : ℕ) (multiple : ∀ d ∈ Finset.Icc 1 q, d ∣ P)
    (ds : List ℕ) (h : ds.length = blockCount q P) (i : ∀ d ∈ ds, d ∈ Finset.Icc 1 q) :
    ∃ es : List ℕ, es.Sublist ds ∧ es.sum = P := by
  have cnt : ∑ d ∈ Finset.Icc 1 q, ds.count d = ds.length := by
    simpa using (Multiset.sum_count_eq_card (s := Finset.Icc 1 q) (m := (ds : Multiset ℕ))
      (by simpa using i))
  have p : (∑ d ∈ Finset.Icc 1 q, (P/d - 1)) < ∑ d ∈ Finset.Icc 1 q, ds.count d := by
    rw [cnt,h,blockCount]
    omega
  obtain ⟨d,t,v⟩ := Finset.exists_lt_of_sum_lt p
  refine ⟨List.replicate (P/d) d,List.replicate_sublist_iff.mpr (by omega),?_⟩
  rw [List.sum_replicate,smul_eq_mul,Nat.div_mul_cancel (multiple d t)]

/-- `lem:period` Uniform deletion of a prescribed positive multiple of the short cycle lengths. -/
theorem remove_period [Fintype A] (P : ℕ)
    (multiple : ∀ d ∈ Finset.Icc 1 (Fintype.card A), d ∣ P)
    (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A)
    (p : chainBound (Fintype.card A) P ≤ xs.length) :
    ∃ ys : List A, ys.length + P = xs.length ∧
      endpoint a ys = endpoint a xs ∧ walkCost c a ys ≤ walkCost c a xs := by
  rw [chainBound,mul_comm] at p
  obtain ⟨ds,h,i,u⟩ := shorter_blocks c hc _ a xs p
  obtain ⟨es,j,v⟩ := removable_sum _ _ multiple ds h i
  simpa only [v] using u es j

/-- `thm:sharedlength` Every history on a subdivided arc has a common bounded length
for all sites with unchanged endpoints and no increase in any site's cost. -/
theorem shared_length [Fintype A] [Nonempty A] {I : Type*} (P : ℕ) (pos : 0 < P)
    (multiple : ∀ d ∈ Finset.Icc 1 (Fintype.card A), d ∣ P)
    (c : I → A → A → ℚ) (hc : ∀ i a b, 0 ≤ c i a b)
    (a b : I → A) (active : I → Bool) (m : ℕ)
    (xs : I → List A) (h : ∀ i, (xs i).length = m) :
    ∃ n < chainBound (Fintype.card A) P, ∃ ys : I → List A,
      (∀ i, (ys i).length = n) ∧ ∀ i,
        chainCharge (c i) (a i) (b i) (active i) (ys i) ≤
        chainCharge (c i) (a i) (b i) (active i) (xs i) := by
  induction m using Nat.strong_induction_on generalizing xs with
  | ind m ih =>
    by_cases f : m < chainBound (Fintype.card A) P
    · exact ⟨m,f,xs,h,fun _ => le_rfl⟩
    have g (i : I) := remove_period P multiple (c i) (hc i) (a i) (xs i)
      (by rw [h];exact le_of_not_gt f)
    choose zs l t w using g
    have low : 0 < chainBound (Fintype.card A) P := by
      unfold chainBound blockCount
      positivity
    obtain ⟨n,e,ys,k,u⟩ := ih (m-P) (by omega) zs fun i => by
      have eq := l i
      rw [h] at eq
      omega
    refine ⟨n,e,ys,k,fun i => (u i).trans ?_⟩
    rw [chainCharge,chainCharge,t]
    exact add_le_add (w i) le_rfl

lemma chain_label [Nonempty A] {B : ℕ} (n : Fin B) (xs : List A) (h : xs.length = n.val) :
    ∃ f : Fin B → A, (List.ofFn f).take n.val = xs := by
  let f (j : Fin B) := if e : j.val < xs.length then xs[j.val] else Classical.arbitrary A
  refine ⟨f,List.ext_getElem (by simp [h]) ?_⟩
  intro j _ e
  simp only [List.getElem_take,List.getElem_ofFn,f, e, ↓reduceDIte]

/-- `thm:global` Finite skeleton, switching and endpoint histories have an optimal
joint assignment on arbitrary subdivisions, with a bounded common length per edge. -/
theorem global_chains [Fintype A] [Nonempty A] {E I H : Type*}
    [Fintype E] [Fintype I] [Fintype H] [Nonempty H]
    (P : ℕ) (pos : 0 < P) (multiple : ∀ d ∈ Finset.Icc 1 (Fintype.card A), d ∣ P)
    (c : H → E → I → A → A → ℚ) (hc : ∀ h e i a b, 0 ≤ c h e i a b)
    (a b : H → E → I → A) (active : H → E → I → Bool) (fee : H → ℚ) :
    ∃ h m xs, compatibleChains m xs ∧ (∀ e, m e < chainBound (Fintype.card A) P) ∧
      ∀ h' m' ys, compatibleChains m' ys →
        historyCost c a b active fee h xs ≤ historyCost c a b active fee h' ys := by
  classical
  let B := chainBound (Fintype.card A) P
  have bpos : 0 < B := by unfold B chainBound blockCount;positivity
  let _ : NeZero B := ⟨bpos.ne'⟩
  let D := (E → Fin B) × (E → I → Fin B → A)
  let decode (d : D) (e : E) (i : I) := (List.ofFn (d.2 e i)).take (d.1 e).val
  obtain ⟨h,d,_,v⟩ := finite_global_optimum
    (fun h : H => fun d : D => historyCost c a b active fee h (decode d))
  refine ⟨h,fun e => (d.1 e).val,decode d,?_,fun e => (d.1 e).isLt,?_⟩
  · intro e i
    simp [decode]
  intro h' m ys f
  have low (e : E) := shared_length P pos multiple (c h' e) (hc h' e)
    (a h' e) (b h' e) (active h' e) (m e) (ys e) (f e)
  choose n upper zs len cost using low
  let g (e : E) : Fin B := ⟨n e,upper e⟩
  choose t k using fun e i => chain_label (g e) (zs e i) (len e i)
  apply (v h' (g,t)).trans
  refine add_le_add le_rfl (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun i _ => ?_)
  have eq : decode (g,t) e i = zs e i := k e i
  rw [eq]
  exact cost e i

lemma charge_on (c : A → A → ℚ) (a b : A) (xs : List A) :
    chainCharge c a b true xs = walkCost c a (xs ++ [b]) := by
  rw [walk_join]
  simp [chainCharge,walkCost]

lemma endpoint_const (a : A) (n : ℕ) : endpoint a (List.replicate n a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,endpoint,ih]

/-- `thm:uniform` Zero diagonals permit one fixed chain length for every site and arc. -/
theorem uniform_chain [Fintype A] (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b)
    (zero : ∀ a, c a a = 0) (a b : A) (on : Bool) (xs : List A) :
    ∃ ys : List A, ys.length = Fintype.card A - 2 ∧
      chainCharge c a b on ys ≤ chainCharge c a b on xs := by
  let m := Fintype.card A - 2
  cases on with
  | false =>
    refine ⟨List.replicate m a,List.length_replicate,?_⟩
    simpa only [chainCharge,Bool.false_eq_true,ite_false,constant_padding_zero c zero,
      add_zero] using walkCost_nonnegative c hc a xs
  | true =>
    obtain ⟨w,l,u,d⟩ := bounded_subdivision c hc a (xs ++ [b])
    rw [endpoint_last,endpoint_last,Option.some.injEq,endpoint_join,endpoint,endpoint] at u
    let k := m + 1 - w.length
    have len : w.length + k = m + 1 := by unfold k m;omega
    let v := w ++ List.replicate k b
    have p : v.length = m + 1 := by simp only [v,List.length_append,List.length_replicate,len]
    have r : endpoint a v = b := by unfold v; rw [endpoint_join,u,endpoint_const]
    have z : walkCost c a v ≤ walkCost c a (xs ++ [b]) := by
      unfold v
      rw [walk_join,u,constant_padding_zero c zero,add_zero]
      exact d
    rcases List.eq_nil_or_concat' v with y|⟨ys,t,y⟩
    · rw [y,List.length_nil] at p
      omega
    rw [y,endpoint_join,endpoint,endpoint] at r
    subst t
    refine ⟨ys,?_,?_⟩
    · rw [y,List.length_append,List.length_singleton] at p
      exact Nat.succ.inj p
    rwa [charge_on,charge_on,← y]

/-- `lem:lcm` The least common multiple is a positive simultaneous period. -/
theorem common_multiple (q : ℕ) :
    0 < (Finset.Icc 1 q).lcm id ∧
      ∀ d ∈ Finset.Icc 1 q, d ∣ (Finset.Icc 1 q).lcm id := by
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_),fun _ h => Finset.dvd_lcm h⟩
  intro d h
  exact Nat.ne_of_gt (Finset.mem_Icc.mp h).1

lemma cycle_nonnegative {q : ℕ} (d : ℕ) (a b : Fin q) : 0 ≤ cycleCharge d a b := by
  unfold cycleCharge
  split <;> norm_num

lemma free_steps {q : ℕ} (d : ℕ) (a : Fin q) (xs : List (Fin q))
    (h : walkCost (cycleCharge d) a xs = 0) :
    (endpoint a xs).val % d = (a.val + xs.length) % d := by
  induction xs generalizing a with
  | nil => simp [endpoint]
  | cons x xs ih =>
    rw [walkCost] at h
    have f := walkCost_nonnegative _ (cycle_nonnegative d) x xs
    have p := cycle_nonnegative d a x
    have e : cycleCharge d a x = 0 := by linarith
    have y : x.val = (a.val+1) % d := by
      unfold cycleCharge at e
      split at e
      · assumption
      norm_num at e
    rw [endpoint,ih x (by linarith),y,Nat.mod_add_mod,List.length_cons]
    congr 1
    omega

lemma free_steps_exist {q : ℕ} (d : ℕ) (hd : d ∈ Finset.Icc 1 q) (m : ℕ) (a : Fin q)
    (ha : a.val < d) :
    ∃ xs : List (Fin q), xs.length = m ∧ walkCost (cycleCharge d) a xs = 0 ∧
      (endpoint a xs).val = (a.val + m) % d := by
  induction m generalizing a with
  | zero => exact ⟨[],rfl,rfl,by simp [endpoint,Nat.mod_eq_of_lt ha]⟩
  | succ m ih =>
    have g := Nat.mod_lt (a.val+1) (Nat.zero_lt_of_lt ha)
    let x : Fin q := ⟨_,g.trans_le (Finset.mem_Icc.mp hd).2⟩
    obtain ⟨xs,h,p,e⟩ := ih x g
    refine ⟨x :: xs,by simp [h],?_,?_⟩
    · rw [walkCost,p,add_zero,cycleCharge,ite_eq_left (show x.val = _ from rfl)]
    rw [endpoint,e,show x.val = (a.val+1) % d from rfl,Nat.mod_add_mod]
    congr 1
    omega

/-- `thm:forced` A family of selected arcs requires a length divisible by every cycle size. -/
theorem forced_length (q : ℕ) [NeZero q] (m : ℕ) :
    (∀ d ∈ Finset.Icc 1 q, ∃ xs : List (Fin q), xs.length = m ∧
      chainCharge (cycleCharge d) 0 0 true xs = 0) ↔ (Finset.Icc 1 q).lcm id ∣ m+1 := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro f d hd
    obtain ⟨xs,e,h⟩ := f d hd
    rw [charge_on] at h
    have r := free_steps d _ _ h
    rw [endpoint_join,endpoint,endpoint,List.length_append,e,List.length_singleton,
      Fin.val_zero, Nat.zero_mod,zero_add] at r
    exact Nat.dvd_iff_mod_eq_zero.mpr r.symm
  intro f d hd
  obtain ⟨xs,e,h,v⟩ := free_steps_exist d hd m 0 (Finset.mem_Icc.mp hd).1
  refine ⟨xs,e,?_⟩
  have eq : ((endpoint (0 : Fin q) xs).val + 1) % d = 0 := by
    rw [v,Fin.val_zero,zero_add,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd (f d hd)
  rw [chainCharge,h,zero_add,ite_eq_left rfl,cycleCharge,eq,Fin.val_zero,ite_eq_left rfl]

lemma dominates_succ {I : Type*} {c : I → A → A → ℚ} {s t : ℕ}
    (d : dominatesLength c s t) : dominatesLength c (s+1) (t+1) := by
  intro i a b on xs h
  cases xs with
  | nil => simp at h
  | cons x xs =>
    obtain ⟨ys,l,z⟩ := d i x b on xs (Nat.succ.inj h)
    refine ⟨x :: ys,by simp [l],?_⟩
    simp only [chainCharge,walkCost,endpoint,add_assoc]
    exact add_le_add le_rfl z

/-- `thm:stop` A length dominated by a shorter one permits a uniform cutoff. -/
theorem length_cutoff {I : Type*} (c : I → A → A → ℚ) (s t : ℕ) (lt : s < t)
    (d : dominatesLength c s t) (m : ℕ) : ∃ n < t, dominatesLength c n m := by
  have more (k : ℕ) : dominatesLength c (s+k) (t+k) := by
    induction k with
    | zero => exact d
    | succ k ih => exact dominates_succ ih
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases u : m < t
    · exact ⟨m,u,fun _ _ _ _ xs h => ⟨xs,h,le_rfl⟩⟩
    obtain ⟨n,h,p⟩ := ih (s+(m-t)) (by omega)
    refine ⟨n,h,?_⟩
    intro i a b on xs r
    obtain ⟨ys,z,g⟩ := more (m-t) i a b on xs (by omega)
    obtain ⟨ws,w,f⟩ := p i a b on ys z
    exact ⟨ws,w,f.trans g⟩

end LinkedParsimonyChallenge
