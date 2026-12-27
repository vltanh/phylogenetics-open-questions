module

public import LinkedParsimony.Subdivision

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony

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

end LinkedParsimony
