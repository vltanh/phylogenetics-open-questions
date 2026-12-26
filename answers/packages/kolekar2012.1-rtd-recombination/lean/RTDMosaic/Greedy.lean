import RTDMosaic.Occurrences

namespace RTDMosaic

theorem greedy_reject_prefix (k ready : ℕ) (xs ys : List ℕ)
    (h : ∀ p ∈ xs, p < ready) :
    greedyFrom k ready (xs ++ ys) = greedyFrom k ready ys := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      have hp := h p (by simp)
      simp [greedyFrom, Nat.not_le.mpr hp,
        ih (fun q hq => h q (by simp [hq]))]

theorem greedy_shift (d k ready : ℕ) (ps : List ℕ) :
    greedyFrom k (d+ready) (offset d ps) = offset d (greedyFrom k ready ps) := by
  unfold offset
  induction ps generalizing ready with
  | nil => rfl
  | cons p ps ih =>
      by_cases h : ready ≤ p
      · have h' : d+ready ≤ d+p := by omega
        simp [greedyFrom, h, h', ih, Nat.add_assoc]
      · have h' : ¬d+ready ≤ d+p := by omega
        simp [greedyFrom, h, h', ih]

theorem greedy_shift_zero (d k : ℕ) (ps : List ℕ) :
    greedyFrom k 0 (offset d ps) = offset d (greedyFrom k 0 ps) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
      simp only [offset, List.map_cons, greedyFrom, Nat.zero_le, if_true]
      simpa [offset, Nat.add_assoc] using
        congrArg (List.cons (d+p)) (greedy_shift d k (p+k) ps)

theorem greedy_small_ready (k ready : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ ps, ready ≤ p) : greedyFrom k ready ps = greedyFrom k 0 ps := by
  cases ps with
  | nil => rfl
  | cons p ps => simp [greedyFrom, h p (by simp)]

theorem greedy_append_separated (k ready : ℕ) (xs ys : List ℕ)
    (hready : ∀ y ∈ ys, ready ≤ y)
    (hsep : ∀ x ∈ xs, ∀ y ∈ ys, x+k ≤ y) :
    greedyFrom k ready (xs ++ ys) = greedyFrom k ready xs ++ greedyFrom k 0 ys := by
  induction xs generalizing ready with
  | nil => simpa [greedyFrom] using greedy_small_ready k ready ys hready
  | cons p ps ih =>
      by_cases hp : ready ≤ p
      · have hnext : ∀ y ∈ ys, p+k ≤ y := fun y hy => hsep p (by simp) y hy
        simp [greedyFrom, hp, ih (p+k) hnext
          (fun x hx y hy => hsep x (by simp [hx]) y hy)]
      · simp [greedyFrom, hp, ih ready hready
          (fun x hx y hy => hsep x (by simp [hx]) y hy)]

theorem interval_add (b n m : ℕ) :
    interval b (n+m) = interval b n ++ interval (b+n) m := by
  simp [interval, offset, List.range_add, List.map_map, Function.comp_def,
    Nat.add_assoc]

theorem progression_cons (b q k : ℕ) :
    progression b (q+1) k = b :: progression (b+k) q k := by
  simp [progression, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem progression_offset (d b q k : ℕ) :
    offset d (progression b q k) = progression (d+b) q k := by
  simp [offset, progression, List.map_map, Function.comp_def, Nat.add_assoc]

/-- The one-run arithmetic progression is derived from the literal overlapping
    occurrences, then greedily selecting the earliest remaining start. -/
theorem greedy_rawRun_step (n k : ℕ) (hk : 0<k) (hn : k ≤ n) :
    greedyFrom k 0 (rawRun n k) =
      0 :: offset k (greedyFrom k 0 (rawRun (n-k) k)) := by
  rw [rawRun, if_pos hn]
  have hfirst : interval 0 (n-k+1) = 0 :: interval 1 (n-k) := by
    simp [interval, offset, List.range_succ_eq_map, Nat.add_comm]
  rw [hfirst]
  simp only [greedyFrom, Nat.zero_le, if_true, zero_add]
  by_cases htwo : k ≤ n-k
  · have hlen : n-k = (k-1)+(n-k-k+1) := by omega
    conv_lhs => rw [hlen, interval_add]
    have hbase : 1+(k-1)=k := by omega
    rw [hbase]
    rw [greedy_reject_prefix k k _ _ (by
      intro p hp; have := (mem_interval _ _ _).mp hp; omega)]
    rw [rawRun, if_pos htwo]
    have hoff : interval k (n-k-k+1) = offset k (interval 0 (n-k-k+1)) := by
      simp [interval, offset, List.map_map, Function.comp_def]
    rw [hoff]
    simpa using greedy_shift k k 0 (interval 0 (n-k-k+1))
  · rw [rawRun, if_neg htwo]
    simp only [greedyFrom, offset, List.map_nil]
    simpa [greedyFrom] using greedy_reject_prefix k k (interval 1 (n-k)) [] (by
      intro p hp; have := (mem_interval _ _ _).mp hp; omega)

theorem greedy_rawRun (n k : ℕ) (hk : 0<k) :
    greedyFrom k 0 (rawRun n k) = progression 0 (n/k) k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : k ≤ n
      · rw [greedy_rawRun_step n k hk hn,
          ih (n-k) (by omega), progression_offset,
          Nat.div_eq_sub_div hk hn, progression_cons]
        simp
      · have hn' : n<k := by omega
        simp [rawRun, hn, Nat.div_eq_of_lt hn', greedyFrom, progression]

theorem greedy_interval (b n k : ℕ) (hk : 0<k) (hn : k ≤ n) :
    greedyFrom k 0 (interval b (n-k+1)) = progression b (n/k) k := by
  have he : interval b (n-k+1)=offset b (rawRun n k) := by
    simp [rawRun, hn, interval, offset, List.map_map, Function.comp_def]
  rw [he, greedy_shift_zero, greedy_rawRun n k hk, progression_offset]
  simp

theorem returnGaps_offset (d k : ℕ) (ps : List ℕ) :
    returnGaps k (offset d ps) = returnGaps k ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases ps with
      | nil => rfl
      | cons q qs =>
          simp only [offset, List.map_cons, returnGaps]
          rw [show d+q-(d+p+k)=q-(p+k) by omega]
          exact congrArg (List.cons (q-(p+k))) ih

theorem returnGaps_bridge (k p q : ℕ) (ps qs : List ℕ) :
    returnGaps k ((p::ps) ++ q::qs) =
      returnGaps k (p::ps) ++ [q-(lastPos (p::ps)+k)] ++ returnGaps k (q::qs) := by
  induction ps generalizing p with
  | nil => simp [returnGaps, lastPos]
  | cons z ps ih =>
      simp only [List.cons_append] at ih ⊢
      simp [returnGaps, lastPos, ih, List.append_assoc]

theorem last_progression (b q k : ℕ) (hq : 0<q) :
    lastPos (progression b q k) = b+(q-1)*k := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  induction q generalizing b with
  | zero => simp [progression_cons, progression, lastPos]
  | succ q ih =>
      rw [progression_cons, progression_cons]
      simp only [lastPos]
      rw [← progression_cons, ih _ (by omega)]
      simp [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem returns_progression (b q k : ℕ) :
    returnGaps k (progression b q k) = List.replicate (q-1) 0 := by
  induction q generalizing b with
  | zero => simp [progression, returnGaps]
  | succ q ih =>
      cases q with
      | zero => simp [progression_cons, progression, returnGaps]
      | succ q =>
          rw [progression_cons, progression_cons]
          simp only [returnGaps, Nat.sub_self]
          rw [← progression_cons, ih]
          simp [List.replicate_succ]

theorem progression_head (b q k : ℕ) (hq : 0<q) :
    progression b q k = b :: progression (b+k) (q-1) k := by
  have h : q=q-1+1 := by omega
  conv_lhs => rw [h]
  exact progression_cons b (q-1) k

theorem histogram_progression_append (b q k next : ℕ) (qs : List ℕ) (hq : 0<q) :
    (returnGaps k (progression b q k ++ next::qs) : Multiset ℕ) =
      Multiset.replicate (q-1) 0 +
      {next-(b+(q-1)*k+k)} + (returnGaps k (next::qs) : Multiset ℕ) := by
  have hhead := progression_head b q k hq
  conv_lhs => rw [hhead, returnGaps_bridge]
  rw [← hhead, returns_progression, last_progression b q k hq, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_singleton]

theorem greedy_a_cons (L a k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    greedyFrom k 0 (literalStarts (train L (a::as)) (List.replicate k Base.A)) =
      progression L (a/k) k ++ offset (L+a)
        (greedyFrom k 0 (literalStarts (train L as) (List.replicate k Base.A))) := by
  rw [starts_a_cons L a k as hk hL ha]
  rw [greedy_append_separated k 0 _ _ (by simp) (by
    intro p hp q hq
    have hp' := (mem_interval _ _ _).mp hp
    have hq' := (mem_offset _ _ _).mp hq
    omega)]
  rw [greedy_interval L a k hk ha, greedy_shift_zero]

theorem greedy_c_cons (L a k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    greedyFrom k 0 (literalStarts (train L (a::as)) (List.replicate k Base.C)) =
      progression 0 (L/k) k ++ offset (L+a)
        (greedyFrom k 0 (literalStarts (train L as) (List.replicate k Base.C))) := by
  rw [starts_c_cons L a k as hk hL ha]
  rw [greedy_append_separated k 0 _ _ (by simp) (by
    intro p hp q hq
    have hp' := (mem_interval _ _ _).mp hp
    have hq' := (mem_offset _ _ _).mp hq
    omega)]
  rw [greedy_interval 0 L k hk hL, greedy_shift_zero]

theorem greedy_a_head (L a k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    ∃ ps, greedyFrom k 0 (literalStarts (train L (a::as))
      (List.replicate k Base.A)) = L::ps := by
  have hq : 0<a/k := Nat.div_pos ha hk
  rw [greedy_a_cons L a k as hk hL ha, progression_head L (a/k) k hq]
  exact ⟨_,rfl⟩

theorem greedy_c_head (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    ∃ ps, greedyFrom k 0 (literalStarts (train L as)
      (List.replicate k Base.C)) = 0::ps := by
  have hq : 0<L/k := Nat.div_pos hL hk
  cases as with
  | nil =>
      rw [starts_c_nil L k hk hL, greedy_interval 0 L k hk hL,
        progression_head 0 (L/k) k hq]
      exact ⟨_,rfl⟩
  | cons a as =>
      rw [greedy_c_cons L a k as hk hL (ha a (by simp)),
        progression_head 0 (L/k) k hq]
      exact ⟨_,rfl⟩

theorem ac_start_lower (L u v p : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L)
    (ha : ∀ a∈as,u+v ≤ a)
    (hp : p ∈ literalStarts (train L as)
      (List.replicate u Base.A ++ List.replicate v Base.C)) : L ≤ p := by
  cases as with
  | nil => rw [starts_ac_nil L u v hu] at hp; simp at hp
  | cons a as =>
      rw [start_ac_cons_iff L a u v p as hu hv hL (ha a (by simp))] at hp
      rcases hp with h|h
      · have := ha a (by simp); omega
      · omega

theorem greedy_ca_eq (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    greedyFrom (u+v) 0 (literalStarts (train L as)
      (List.replicate u Base.C ++ List.replicate v Base.A)) =
    literalStarts (train L as) (List.replicate u Base.C ++ List.replicate v Base.A) := by
  revert ha
  induction as with
  | nil => intro ha; rw [starts_ca_nil L u v hv]; rfl
  | cons a as ih =>
      intro ha
      have ha₁ := ha a (by simp)
      have ha₂ : ∀ x∈as,u+v ≤ x := fun x hx => ha x (by simp [hx])
      rw [starts_ca_cons L a u v as hu hv hL ha₁]
      rw [greedy_append_separated (u+v) 0 _ _ (by simp) (by
        intro p hp q hq
        simp only [List.mem_singleton] at hp
        have := (mem_offset _ _ _).mp hq
        omega)]
      rw [greedy_shift_zero, ih ha₂]
      simp [greedyFrom]

theorem greedy_ac_eq (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    greedyFrom (u+v) 0 (literalStarts (train L as)
      (List.replicate u Base.A ++ List.replicate v Base.C)) =
    literalStarts (train L as) (List.replicate u Base.A ++ List.replicate v Base.C) := by
  revert ha
  induction as with
  | nil => intro ha; rw [starts_ac_nil L u v hu]; rfl
  | cons a as ih =>
      intro ha
      have ha₁ := ha a (by simp)
      have ha₂ : ∀ x∈as,u+v ≤ x := fun x hx => ha x (by simp [hx])
      rw [starts_ac_cons L a u v as hu hv hL ha₁]
      rw [greedy_append_separated (u+v) 0 _ _ (by simp) (by
        intro p hp q hq
        simp only [List.mem_singleton] at hp
        have hq' := (mem_offset _ _ _).mp hq
        have hmin := ac_start_lower L u v (q-(L+a)) as hu hv hL ha₂ hq'.2
        omega)]
      rw [greedy_shift_zero, ih ha₂]
      simp [greedyFrom]

theorem returns_prepend_offset (k p d q : ℕ) (qs : List ℕ) :
    returnGaps k (p :: offset d (q::qs)) =
      (d+q-(p+k)) :: returnGaps k (q::qs) := by
  change (d+q-(p+k)) :: returnGaps k (offset d (q::qs)) = _
  rw [returnGaps_offset]

theorem bridge_a_arithmetic (L a k : ℕ) (hk : 0<k) (ha : k ≤ a) :
    L+a+L-(L+(a/k-1)*k+k)=L+a%k := by
  have hq : 0<a/k := Nat.div_pos ha hk
  have hq₁ : a/k-1+1=a/k := by omega
  have hm : (a/k-1)*k+k=k*(a/k) := by nlinarith
  have he := Nat.mod_add_div a k
  omega

theorem bridge_c_arithmetic (L a k : ℕ) (hk : 0<k) (hL : k ≤ L) :
    L+a-((L/k-1)*k+k)=a+L%k := by
  have hq : 0<L/k := Nat.div_pos hL hk
  have hq₁ : L/k-1+1=L/k := by omega
  have hm : (L/k-1)*k+k=k*(L/k) := by nlinarith
  have he := Nat.mod_add_div L k
  omega

end RTDMosaic
