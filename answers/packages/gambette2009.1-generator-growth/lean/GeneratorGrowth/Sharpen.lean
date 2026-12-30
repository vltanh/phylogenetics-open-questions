module

public import GeneratorGrowth.Ports

public section
noncomputable section
namespace GeneratorGrowth
open Finset
attribute [local instance] Classical.propDecidable

theorem weighted_assignments {A B : Type*} [Fintype A] [Fintype B] (capacity : B → ℕ) :
    Fintype.card (Assignments (A := A) capacity) * (∏ b, (capacity b).factorial) ≤
      (Fintype.card A).factorial := by
  classical
  let M := Assignments (A := A) capacity
  let P := ∀ b, Equiv.Perm (Fin (capacity b))
  let T := (b : B) × Fin (capacity b)
  let code : M → A ≃ T := fun f => Classical.choose (assignment_realization capacity f.1 f.2)
  have hc : ∀ f a, (code f a).1 = f.1 a :=
    fun f => Classical.choose_spec (assignment_realization capacity f.1 f.2)
  let joint : M × P → A ≃ T := fun j => (code j.1).trans (Equiv.sigmaCongrRight j.2)
  have inj : Function.Injective joint := by
    rintro ⟨f,p⟩ ⟨g,q⟩ eq
    have same : f = g := by
      apply Subtype.ext
      funext a
      exact (hc f a).symm.trans ((congrArg (fun E : A ≃ T => (E a).1) eq).trans (hc g a))
    subst g
    have perm : p = q := by
      funext b
      apply Equiv.ext
      intro j
      obtain ⟨a,ha⟩ := (code f).surjective (⟨b,j⟩ : T)
      have h := DFunLike.congr_fun eq a
      change Equiv.sigmaCongrRight p (code f a) = Equiv.sigmaCongrRight q (code f a) at h
      rw [ha] at h
      simpa using h
    exact Prod.ext rfl perm
  have count : Fintype.card P = ∏ b, (capacity b).factorial := by
    unfold P
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro b _
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      (Nat.card_perm (α := Fin (capacity b)))
  by_cases someMap : Nonempty M
  · obtain ⟨f⟩ := someMap
    have size := Fintype.card_le_of_injective joint inj
    rw [Fintype.card_prod,count] at size
    exact size.trans ((card_eq_of_fintypes _ _).trans (card_equivalences (code f))).le
  · let : IsEmpty M := ⟨fun f => someMap ⟨f⟩⟩
    simp [← show M = Assignments (A := A) capacity from rfl]

variable {V : Type*} [Fintype V] [DecidableEq V]

private def hybrids (t : V → Kind) := univ.filter (fun v => (t v).input = 2)

private theorem hybrid_card {k : ℕ} (P : Ordered V k) :
    (hybrids P.1.1).card = k := by
  have agree (v) := (P.2.1.1 v).symm
  unfold hybrids
  simp_rw [agree]
  exact P.2.2.2.2.2

omit [DecidableEq V] in
private theorem perms (t : V → Kind) :
    (∏ v, (t v).input.factorial) = 2^(hybrids t).card := by
  have eq (v) : (t v).input.factorial = if (t v).input = 2 then 2 else 1 := by
    cases t v <;> decide
  simp_rw [eq]
  rw [← prod_filter,prod_const]
  rfl

private def sinks (t : V → Kind) := univ.filter (fun v => t v = Kind.sink)

private theorem sink_balance {k : ℕ} (P : Ordered V k) :
    Fintype.card V + 1 = 2*k + (sinks P.1.1).card := by
  have out := ordered_port_card P
  simp only [OutPort,Fintype.card_sigma,Fintype.card_fin] at out
  have split (v : V) : (P.1.1 v).output + (if (P.1.1 v).input = 2 then 1 else 0) +
      (if P.1.1 v = Kind.sink then 1 else 0) = 2 := by
    cases P.1.1 v <;> rfl
  have h := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => split v)
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,sum_const,card_univ,smul_eq_mul] at h
  change _ + (hybrids P.1.1).card + (sinks P.1.1).card = _ at h
  rw [hybrid_card P,out] at h
  obtain ⟨r,_⟩ := P.2.2.1
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨r⟩)
  omega

private abbrev Label (V : Type*) [Fintype V] (k : ℕ) :=
  V × {S : Finset V // S.card = k} ×
    {T : Finset (Fin k) // T.card = Fintype.card V + 1 - 2*k}

private def order (S : Finset V) {k : ℕ} (hk : S.card = k) : S ≃ Fin k :=
  Fintype.equivFinOfCardEq (by simpa using hk)

private def decode {k : ℕ} (p : Label V k) (v : V) : Kind :=
  if v = p.1 then .root else
  if m : v ∈ p.2.1.1 then
    if order _ p.2.1.2 ⟨v,m⟩ ∈ p.2.2.1 then .sink else .through
  else .split

private theorem label_exists {k : ℕ} (P : Ordered V k) : ∃ p : Label V k, P.1.1 = decode p := by
  obtain ⟨r,hr⟩ := P.2.2.1
  let S := hybrids P.1.1
  let e := order S (hybrid_card P)
  let m := univ.filter (fun i => P.1.1 (e.symm i).1 = Kind.sink)
  have mcard : m.card = (sinks P.1.1).card := by
    refine card_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ eq
      exact e.symm.injective (Subtype.ext eq)
    · intro v hv
      have he := (mem_filter.mp hv).2
      have h : v ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [he]; rfl⟩
      exact ⟨e ⟨v,h⟩,by simp [m,he],by simp⟩
  have count : m.card = Fintype.card V + 1 - 2*k := by
    rw [mcard,sink_balance P]
    omega
  refine ⟨⟨r,⟨S,hybrid_card P⟩,⟨m,count⟩⟩,?_⟩
  funext v
  have key : (P.1.1 v).input = 0 ↔ v = r := by
    rw [← P.2.1.1]
    exact ⟨root_unique hr, fun h => h.symm ▸ hr.1⟩
  by_cases isr : v = r
  · have zer := key.mpr isr
    subst v
    simp only [decode,↓reduceIte]
    cases eq : P.1.1 r <;> simp [eq,Kind.input] at zer ⊢
  by_cases hv : v ∈ S
  · have two := (mem_filter.mp hv).2
    have code : e ⟨v,hv⟩ ∈ m ↔ P.1.1 v = Kind.sink := by simp [m]
    simp only [decode,isr,↓reduceIte,hv]
    change P.1.1 v = (if e ⟨v,hv⟩ ∈ m then .sink else .through)
    simp only [code]
    cases eq : P.1.1 v <;> simp [eq,Kind.input] at two ⊢
  · have ne : (P.1.1 v).input ≠ 2 := fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    have nz := mt key.mp isr
    simp only [decode,isr,↓reduceIte,hv]
    cases eq : P.1.1 v <;> simp [eq,Kind.input] at ne nz ⊢

theorem sink_count (k : ℕ) :
    Fintype.card (Ordered V k) * 2^k ≤
      Fintype.card V * (Fintype.card V).choose k *
        k.choose (Fintype.card V+1-2*k) * (Fintype.card V+k-1).factorial := by
  classical
  choose key hk using (label_exists (V := V) (k := k))
  have single (p : Label V k) :
      Fintype.card {P // key P = p} * 2^k ≤ (Fintype.card V+k-1).factorial := by
    let t := decode p
    let Fiber := {P // key P = p}
    have kind (P : Fiber) : P.1.1.1 = t := (hk P.1).trans (congrArg decode P.2)
    have htyped (P : Fiber) : Typed t P.1.1.2 := by
      rw [← kind P]
      exact P.1.2.1
    let encode : Fiber → Assignments (A := OutPort t) (fun v => (t v).input) := fun P =>
      ⟨targets t P.1.1.2, fun v =>
        (card_eq_of_fintypes _ _).trans (targets_capacity (htyped P) v)⟩
    have henc : Function.Injective encode := by
      intro P Q heq
      have ht : P.1.1.1 = Q.1.1.1 := (kind P).trans (kind Q).symm
      have ho : P.1.1.2 = Q.1.1.2 := targets_injective (htyped P) (htyped Q)
        (congrArg Subtype.val heq)
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ht ho
    by_cases hn : Nonempty Fiber
    · obtain ⟨P⟩ := hn
      have hout : Fintype.card (OutPort t) = Fintype.card V + k - 1 := by
        rw [← kind P]
        exact ordered_port_card P.1
      have mul := weighted_assignments (A := OutPort t) (fun v => (t v).input)
      have eqn : (hybrids t).card = k := by rw [← kind P]; exact hybrid_card P.1
      rw [perms t,hout,eqn] at mul
      exact (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective encode henc)).trans mul
    · let : IsEmpty Fiber := ⟨fun P => hn ⟨P⟩⟩
      simp
  have total := sum_le_sum (s := univ) (fun p _ => single p)
  rw [← sum_mul,← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv key)] at total
  have labels : Fintype.card (Label V k) = Fintype.card V * ((Fintype.card V).choose k * k.choose (Fintype.card V+1-2*k)) := by
    simp [Label,Fintype.card_finset_len]
  rw [sum_const,card_univ,smul_eq_mul,labels] at total
  exact total.trans_eq (by ring)

theorem typed_count (k : ℕ) :
    Fintype.card (Ordered V k) ≤
      Fintype.card V * (Fintype.card V).choose k * (Fintype.card V+k-1).factorial := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  refine (sink_count k).trans ?_
  rw [mul_right_comm _ (k.choose _)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

theorem port_bound (k : ℕ) :
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
      Fintype.card V * (Fintype.card V).choose k * (Fintype.card V+k-1).factorial :=
  (Nat.mul_le_mul_right _ (source_class_le_ordered (V := V) k)).trans
    ((ordered_labelling_bound k).trans (typed_count k))

private theorem binomial_row (n k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (SourceClass (Fin n) k) * k.factorial ≤
      (n+k).choose (2*k) * (2*k).factorial := by
  have h := port_bound (V := Fin n) k
  simp only [Fintype.card_fin] at h
  by_cases fit : k ≤ n
  · have fact : n*(n+k-1).factorial ≤ (n+k).factorial := by
      conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n+k),Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    have row := Nat.choose_mul_factorial_mul_factorial fit
    have col := Nat.choose_mul_factorial_mul_factorial (by omega : 2*k ≤ n+k)
    rw [show n+k-2*k=n-k by omega] at col
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (n-k))
    rw [col]
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    calc
      _ = (Fintype.card (SourceClass (Fin n) k) * n.factorial) *
            (k.factorial * (n-k).factorial) := by ring
      _ ≤ (n * n.choose k * (n+k-1).factorial) * (k.factorial * (n-k).factorial) :=
            Nat.mul_le_mul_right _ h
      _ = n.factorial * (n * (n+k-1).factorial) := by rw [← row]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ fact
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), mul_zero,zero_mul] at h
    have zero : Fintype.card (SourceClass (Fin n) k) ≤ 0 :=
      Nat.le_of_mul_le_mul_right (by simpa using h) (Nat.factorial_pos n)
    simp [Nat.eq_zero_of_le_zero zero]

theorem binomial_upper (k : ℕ) (hk : 1 ≤ k) :
    g k * k.factorial ≤ (4*k).choose (2*k+1) * (2*k).factorial := by
  classical
  have rows (m : ℕ) : (∑ n ∈ range m, (n+k).choose (2*k)) = (m+k).choose (2*k+1) := by
    induction m with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : k < 2*k+1)]
    | succ m ih =>
      rw [sum_range_succ,ih,show m+1+k=m+k+1 by omega,Nat.choose_succ_succ,add_comm]
  unfold g
  rw [sum_mul]
  apply (sum_le_sum (s := range (3*k)) (fun n _ => binomial_row n k hk)).trans_eq
  rw [← sum_mul,rows,show 3*k+k=4*k by omega]

theorem sharp_upper (k : ℕ) (hk : 1 ≤ k) : g k ≤ (32*k)^k := by
  have bound := binomial_upper k hk
  have tail := factorial_tail_bound k k (2*k) (by omega)
  rw [show k+k=2*k by omega] at tail
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  refine bound.trans ((Nat.mul_le_mul (Nat.choose_le_two_pow _ _) tail).trans_eq ?_)
  rw [pow_mul]
  calc
    _ = (2^4*(2*k))^k * k.factorial := by rw [mul_pow (2^4) (2*k)]; ac_rfl
    _ = _ := by congr 2; ring

private theorem sink_row (n k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (SourceClass (Fin n) k) * k.factorial * 2^k ≤
      (n+k).choose (2*k) * (2*k).factorial * k.choose (n+1-2*k) := by
  have lab := (Nat.mul_le_mul_right _ (source_class_le_ordered (V := Fin n) k)).trans
    (ordered_labelling_bound k)
  have h := (Nat.mul_le_mul_right (2^k) lab).trans (sink_count k)
  rw [mul_right_comm _ (k.choose _)] at h
  simp only [Fintype.card_fin] at h
  by_cases fit : k ≤ n
  · have fact : n*(n+k-1).factorial ≤ (n+k).factorial := by
      conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n+k),Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    have row := Nat.choose_mul_factorial_mul_factorial fit
    have col := Nat.choose_mul_factorial_mul_factorial (by omega : 2*k ≤ n+k)
    rw [show n+k-2*k=n-k by omega] at col
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (n-k))
    rw [mul_right_comm _ (k.choose _),col]
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    calc
      _ = (Fintype.card (SourceClass (Fin n) k) * n.factorial * 2^k) *
            (k.factorial * (n-k).factorial) := by ring
      _ ≤ (n * n.choose k * (n+k-1).factorial * k.choose (n+1-2*k)) *
            (k.factorial * (n-k).factorial) := Nat.mul_le_mul_right _ h
      _ = n.factorial * (n * (n+k-1).factorial) * k.choose (n+1-2*k) := by
        rw [← row]; ring
      _ ≤ _ := by rw [← mul_assoc n.factorial (n+k).factorial]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fact)
  · have zero := binomial_row n k hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n+k < 2*k),zero_mul] at zero
    rw [Nat.eq_zero_of_le_zero zero,zero_mul]
    exact Nat.zero_le _

private theorem vacant (n k : ℕ) (hn : n+1 < 2*k) :
    Fintype.card (SourceClass (Fin n) k) = 0 := by
  have none : IsEmpty (Ordered (Fin n) k) := by
    refine ⟨fun P => ?_⟩
    have h := sink_balance P
    rw [Fintype.card_fin] at h
    omega
  have le := source_class_le_ordered (V := Fin n) k
  exact Nat.eq_zero_of_le_zero (by simpa using le)

theorem sink_upper (k : ℕ) (hk : 1 ≤ k) :
    g k * k.factorial * 2^k ≤
      (∑ s ∈ range (k+1), (3*k-1+s).choose (2*k) * k.choose s) * (2*k).factorial := by
  classical
  unfold g
  rw [show 3*k = (2*k-1)+(k+1) by omega,sum_range_add]
  have pre : (∑ n ∈ range (2*k-1), Fintype.card (SourceClass (Fin n) k)) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [mem_range] at hn
    exact vacant n k (by omega)
  rw [pre,zero_add,show 2*k-1+(k+1)=3*k by omega,sum_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro s _
  have h := sink_row (2*k-1+s) k hk
  rw [show 2*k-1+s+k=3*k-1+s by omega,show 2*k-1+s+1-2*k=s by omega,
      mul_right_comm _ (2*k).factorial] at h
  exact h

theorem sink_power (k : ℕ) (hk : 1 ≤ k) :
    2 * (g k * k.factorial) ≤ 12^k * (2*k).factorial := by
  have h := sink_upper k hk
  have series : (∑ s ∈ range (k+1), 2^s * k.choose s) = 3^k := by
    simpa only [one_pow,mul_one,Nat.cast_id,show (2:ℕ)+1=3 by rfl] using (add_pow (2:ℕ) 1 k).symm
  have estimate : (∑ s ∈ range (k+1), (3*k-1+s).choose (2*k) * k.choose s) ≤
      2^(3*k-1) * 3^k := by
    rw [← series,mul_sum]
    apply sum_le_sum
    intro s _
    rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [mul_assoc 2]
  refine (Nat.mul_le_mul_left 2 (h.trans (Nat.mul_le_mul_right _ estimate))).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← pow_succ',show 3*k-1+1=3*k by omega,pow_mul]
  rw [← mul_pow, mul_right_comm _ (2*k).factorial,← mul_pow]
  rfl

theorem generator_ceiling (k : ℕ) (hk : 1 ≤ k) : 2 * g k ≤ (24*k)^k := by
  have h := sink_power k hk
  have tail := factorial_tail_bound k k (2*k) (by omega)
  rw [show k+k=2*k by omega] at tail
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  rw [mul_assoc]
  refine (h.trans (Nat.mul_le_mul_left _ tail)).trans_eq ?_
  rw [← mul_assoc,mul_right_comm _ k.factorial,← mul_pow,show 12*(2*k)=24*k by ring]

theorem factorial_envelope (k : ℕ) (hk : 1 ≤ k) : 2 * g k ≤ 48^k * k.factorial := by
  have row := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  rw [show 2*k-k=k by omega] at row
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  rw [mul_assoc 2]
  refine (sink_power k hk).trans ?_
  rw [← row,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)).trans_eq ?_
  rw [pow_mul,← mul_pow]
  rfl

end GeneratorGrowth
