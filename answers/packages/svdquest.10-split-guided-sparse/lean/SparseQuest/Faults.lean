module
public import SparseQuest.Design
public import SparseQuest.Witness
public import SparseQuest.Maximal
import SparseQuest.Total

@[expose] public noncomputable section
namespace SparseQuest
open Finset

section
variable {α : Type*}

private lemma labels_cons (q : Finset α) (h : List (Reply α)) (b : Resolution α) :
    labels ((q,some b)::h) = (q,b) :: labels h := rfl

private lemma labels_none (q : Finset α) (h : List (Reply α)) :
    labels ((q,none)::h) = labels h := rfl

variable [DecidableEq α]

private lemma strike_order (A : Split α) (q : Finset α) (u : Option (Resolution α))
    (h : List (Reply α)) : strikes A h ≤ strikes A ((q,u)::h) := by
  cases u with
  | none => exact le_rfl
  | some b =>
    simp only [strikes,labels_cons,List.filter_cons]
    split <;> simp

private lemma one_struck (A B : Split α) (q : Finset α) (b : Resolution α)
    (w : Witnesses q A B) (h : List (Reply α)) :
    strikes A h < strikes A ((q,some b)::h) ∨ strikes B h < strikes B ((q,some b)::h) := by
  unfold Witnesses at w
  cases ha : restrictSplit A q <;> cases hb : restrictSplit B q <;> simp [ha,hb] at w
  simp only [strikes,labels_cons,List.filter_cons,ha,hb]
  split_ifs <;> simp_all

private lemma strike_limit (T : Finset (Split α)) (ct : CompatibleSet T)
    (A : Split α) (ha : A ∈ T) (h : List (Reply α)) :
    strikes A h + score T (labels h) ≤ (labels h).length := by
  classical
  unfold strikes score
  generalize labels h = d
  induction d with
  | nil => simp
  | cons o d ih =>
    simp only [List.filter_cons,List.length_cons]
    split_ifs with hc hd hd <;> try simp only [List.length_cons]
    all_goals try omega
    obtain ⟨ne,neq⟩ := of_decide_eq_true hc
    obtain ⟨C,hC,e⟩ := of_decide_eq_true hd
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ne
    exact (neq (hu.trans (congrArg some (compatible_restrictions A C o.1 u o.2
      (ct _ ha _ hC) hu e)))).elim

private lemma label_step (T : Finset (Split α)) (o : Query α) (qs : List (Query α)) :
    score T (o::qs) = (if (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty
      then 1 else 0) + score T qs := by
  classical
  have hit : (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty ↔ Displays T o := by
    simp [Finset.Nonempty,Displays]
  unfold score
  simp only [List.filter_cons,hit,decide_eq_true_eq]
  split <;> simp [Nat.add_comm]

private lemma clean_progress (X T : Finset (Split α)) (ct : CompatibleSet T)
    (e : ℕ) (h : List (Reply α)) (q : Finset α) (b : Resolution α)
    (w : ∃ A ∈ live X e h, ∃ B ∈ live X e h, Witnesses q A B)
    (good : Displays T (q,b)) :
    ∃ A ∈ X \ T, min (e+1) (strikes A h) < min (e+1) (strikes A ((q,some b)::h)) := by
  have aux (A : Split α) (ha : A ∈ live X e h)
      (hs : strikes A h < strikes A ((q,some b)::h)) :
      A ∈ X \ T ∧ min (e+1) (strikes A h) < min (e+1) (strikes A ((q,some b)::h)) := by
    obtain ⟨hx,hle⟩ := mem_filter.mp ha
    refine ⟨mem_sdiff.mpr ⟨hx,?_⟩,by omega⟩
    intro ht
    obtain ⟨C,hC,hb⟩ := good
    simp only [strikes,labels_cons,List.filter_cons] at hs
    split at hs
    · rename_i hc
      obtain ⟨ne,neq⟩ := of_decide_eq_true hc
      obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ne
      exact neq (hu.trans (congrArg some (compatible_restrictions A C q u b
        (ct _ ht _ hC) hu hb)))
    · exact lt_irrefl _ hs
  obtain ⟨A,ha,B,hb,w⟩ := w
  rcases one_struck A B q b w h with hs|hs
  · exact ⟨A,aux A ha hs⟩
  · exact ⟨B,aux B hb hs⟩

private lemma tally (A B : Split α) (h : List (Reply α)) :
    (((h.map Prod.fst).filter fun q => decide (Witnesses q A B)).length + (labels h).length) ≤
      strikes A h + strikes B h + h.length := by
  induction h with
  | nil => simp [strikes,labels]
  | cons o h ih =>
    obtain ⟨q,u⟩ := o
    have h₁ := strike_order A q u h
    have h₂ := strike_order B q u h
    simp only [List.map_cons,List.filter_cons,List.length_cons]
    split
    · rename_i hw
      cases u with
      | none => rw [labels_none,List.length_cons]; omega
      | some b =>
        have h₃ := one_struck A B q b (of_decide_eq_true hw) h
        rw [labels_cons,List.length_cons,List.length_cons]
        omega
    · cases u <;> simp only [labels_cons,labels_none,List.length_cons] at * <;> omega

private lemma debit (X T : Finset (Split α)) (ct : CompatibleSet T)
    (S : Finset (Finset α)) (e : ℕ) (h : List (Reply α)) (run : FaultTrace X S e h) :
    score T (labels h) ≤ ∑ A ∈ X \ T, min (e+1) (strikes A h) := by
  induction run with
  | start => simp [score,labels]
  | @next h q u prior ask ih =>
    have weak (A : Split α) :
        min (e+1) (strikes A h) ≤ min (e+1) (strikes A ((q,u)::h)) :=
      min_le_min_left _ (strike_order A q u h)
    cases u with
    | none => exact ih
    | some b =>
      rw [labels_cons,label_step]
      split
      · rename_i hit
        have ok : Displays T (q,b) := by simpa [Finset.Nonempty,Displays] using hit
        have strong := clean_progress X T ct e h q b ask.2.2 ok
        have lt := sum_lt_sum (s := X \ T) (fun A _ => weak A) strong
        omega
      · rw [zero_add]
        exact ih.trans (sum_le_sum fun A _ => weak A)

end

theorem faultProgress {α : Type*} [DecidableEq α]
    (X : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (rich : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      2*e+z+1 ≤ (S.filter fun q => Witnesses q A B).card)
    (h : List (Reply α)) (erased : h.length - (labels h).length ≤ z)
    (conflict : ¬ CompatibleSet (live X e h)) :
    ∃ q, available X S e h q := by
  unfold CompatibleSet at conflict
  push Not at conflict
  obtain ⟨A,ha,B,hb,hc⟩ := conflict
  obtain ⟨xa,ca⟩ := mem_filter.mp ha
  obtain ⟨xb,cb⟩ := mem_filter.mp hb
  have h₁ := rich A xa B xb hc
  have h₂ := tally A B h
  by_contra bad
  have sub : (S.filter fun q => Witnesses q A B) ⊆
      ((h.map Prod.fst).filter fun q => decide (Witnesses q A B)).toFinset := by
    intro q hq
    obtain ⟨hs,hw⟩ := mem_filter.mp hq
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,decide_eq_true hw⟩)
    by_contra fresh
    exact bad ⟨q,hs,fresh,A,ha,B,hb,hw⟩
  have h₃ := (card_le_card sub).trans (List.toFinset_card_le _)
  omega

theorem faultBudget {α : Type*} [DecidableEq α]
    (X T : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (ct : CompatibleSet T) (sub : T ⊆ X)
    (h : List (Reply α)) (run : FaultTrace X S e h)
    (wrong : (labels h).length - score T (labels h) ≤ e)
    (erased : h.length - (labels h).length ≤ z) :
    (h.map Prod.fst).Nodup ∧
    h.length ≤ (X.card - T.card)*(e+1) + e + z := by
  constructor
  · clear wrong erased
    induction run with
    | start => simp
    | next _ _ ask ih => exact List.nodup_cons.mpr ⟨ask.2.1,ih⟩
  have h₁ := debit X T ct S e h run
  have h₂ : (∑ A ∈ X \ T, min (e+1) (strikes A h)) ≤ ∑ _ ∈ X \ T, (e+1) :=
    sum_le_sum fun _ _ => min_le_left _ _
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at h₂
  omega

theorem faultRecovery {α : Type*} [DecidableEq α]
    (V : Finset α) (r : α) (X T : Finset (Split α)) (e : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (tree : BinarySystem V r T) (sub : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) (h : List (Reply α))
    (wrong : (labels h).length - score T (labels h) ≤ e)
    (done : CompatibleSet (live X e h)) :
    live X e h = T ∧
      ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
        score U (labels h) < score T (labels h) := by
  have keep (U : Finset (Split α)) (comp : CompatibleSet U) (incl : U ⊆ X)
      (low : (labels h).length - score U (labels h) ≤ e) :
      U ⊆ live X e h := by
    intro A ha
    have := strike_limit U comp A ha h
    exact mem_filter.mpr ⟨incl ha,by omega⟩
  have eq := binaryMaximal V r T (live X e h) inV enough tree (keep T tree.2.1 sub wrong)
    done (fun A ha => valid A (mem_filter.mp ha).1)
  refine ⟨eq,?_⟩
  intro U bu su diff
  by_contra! hU
  have ht := keep U bu.2.1 su (by omega)
  rw [eq] at ht
  exact diff (eq_of_subset_of_card_le ht (by rw [bu.2.2,tree.2.2]))

theorem faultPlan {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (valid : ∀ A ∈ X, ValidSplit V r A)
    (rich : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      2*e+z+1 ≤ (S.filter fun q => Witnesses q A B).card)
    (label : Finset (Split α) → ↥S → Resolution α)
    (truth : ∀ T, BinarySystem V r T → T ⊆ X → ∀ q : ↥S, Displays T (q.val,label T q)) :
    ∃ p : Plan (Finset (Split α)) ↥S (Option (Resolution α)),
      p.fresh univ ∧ p.budget ((X.card - (V.card-3))*(e+1) + e + z) ∧
      ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z := by
  let N := (X.card - (V.card-3))*(e+1) + e + z
  let unused (h : List (Reply α)) := univ.filter fun q : ↥S => q.val ∉ h.map Prod.fst
  have aux (d : ℕ) (h : List (Reply α)) (hd : d + h.length = N)
      (run : FaultTrace X S e h) :
      ∃ p : Plan (Finset (Split α)) ↥S (Option (Resolution α)),
        p.fresh (unused h) ∧ p.budget d ∧
        ∀ T, BinarySystem V r T → T ⊆ X → ∀ a b : ℕ,
          (labels h).length - score T (labels h) + a ≤ e →
          h.length - (labels h).length + b ≤ z → p.resilient label T a b := by
    induction d generalizing h with
    | zero =>
      refine ⟨.guess (live X e h),trivial,by simp [Plan.budget],?_⟩
      intro T bt ht a b ha hb
      have comp : CompatibleSet (live X e h) := by
        by_contra bad
        obtain ⟨q,hq⟩ := faultProgress X S e z rich h (by omega) bad
        let u := label T ⟨q,hq.1⟩
        have hit : (T.filter (fun A => restrictSplit A q = some u)).Nonempty := by
          simpa [Finset.Nonempty,Displays,u] using truth T bt ht ⟨q,hq.1⟩
        have bound := (faultBudget X T S e z bt.2.1 ht ((q,some u)::h)
          (.next _ run hq) (by rw [labels_cons,label_step,List.length_cons,ite_eq_left hit]; omega)
          (by rw [labels_cons,List.length_cons,List.length_cons]; omega)).2
        rw [bt.2.2,List.length_cons] at bound
        unfold N at hd
        omega
      exact (faultRecovery V r X T e inV enough bt ht valid h (by omega) comp).1
    | succ d ih =>
      by_cases ok : ∃ q, available X S e h q
      · obtain ⟨q,hq⟩ := ok
        let ask : ↥S := ⟨q,hq.1⟩
        have cont (u : Option (Resolution α)) := ih ((q,u)::h)
          (by rw [List.length_cons];omega) (.next u run hq)
        choose child fresh budget success using cont
        have fresh' : (Plan.ask ask child).fresh (unused h) := by
          rw [Plan.fresh]
          refine ⟨mem_filter.mpr ⟨mem_univ _,hq.2.1⟩,?_⟩
          intro u
          have eq : (unused h).erase ask = unused ((q,u)::h) := by
            ext a
            simp [unused,ask,Subtype.ext_iff]
          rw [eq]
          exact fresh u
        refine ⟨.ask ask child,fresh',budget,?_⟩
        intro T bt ht a b ha hb
        have hit : (T.filter (fun A => restrictSplit A q = some (label T ask))).Nonempty := by
          simpa [Finset.Nonempty,Displays,ask] using truth T bt ht ask
        rw [Plan.resilient]
        refine ⟨success _ T bt ht a b ?_ ?_,?_,?_⟩
        · rw [labels_cons,label_step,List.length_cons,ite_eq_left hit]
          omega
        · rw [labels_cons,List.length_cons,List.length_cons]
          omega
        · intro he c
          apply success _ T bt ht
          · rw [labels_cons,label_step,List.length_cons]
            omega
          · rw [labels_cons,List.length_cons,List.length_cons]
            omega
        · intro hz
          apply success _ T bt ht
          · exact ha
          · rw [labels_none,List.length_cons]
            omega
      · refine ⟨.guess (live X e h),trivial,by simp [Plan.budget],?_⟩
        intro T bt ht a b ha hb
        have comp : CompatibleSet (live X e h) :=
          by_contra (fun bad => ok (faultProgress X S e z rich h (by omega) bad))
        exact (faultRecovery V r X T e inV enough bt ht valid h (by omega) comp).1
  obtain ⟨p,fresh,budget,success⟩ := aux N [] rfl .start
  exact ⟨p,by simpa [unused] using fresh,budget,fun T bt ht => success T bt ht e z (by simp [labels]) (by simp [labels])⟩

theorem fixedFaultPlan {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (valid : ∀ A ∈ X, ValidSplit V r A)
    (rich : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      2*e+z+1 ≤ (S.filter fun q => Witnesses q A B).card)
    (label : Finset (Split α) → ↥S → Resolution α)
    (truth : ∀ T, BinarySystem V r T → T ⊆ X → ∀ q : ↥S, Displays T (q.val,label T q)) :
    ∃ (qs : List ↥S) (p : Plan (Finset (Split α)) ↥S (Option (Resolution α))),
      qs.Nodup ∧ qs.length = S.card ∧ p.fixed qs ∧
      ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z := by
  have aux (qs : List ↥S) (h : List (Reply α))
      (all : ∀ q : ↥S, q ∈ qs ∨ q.val ∈ h.map Prod.fst) :
      ∃ p : Plan (Finset (Split α)) ↥S (Option (Resolution α)), p.fixed qs ∧
        ∀ T, BinarySystem V r T → T ⊆ X → ∀ a b : ℕ,
          (labels h).length - score T (labels h) + a ≤ e →
          h.length - (labels h).length + b ≤ z → p.resilient label T a b := by
    induction qs generalizing h with
    | nil =>
      refine ⟨.guess (live X e h),by simp [Plan.fixed],?_⟩
      intro T bt ht a b ha hb
      have comp : CompatibleSet (live X e h) := by
        by_contra bad
        obtain ⟨q,hq⟩ := faultProgress X S e z rich h (by omega) bad
        exact hq.2.1 ((all ⟨q,hq.1⟩).resolve_left (by simp))
      exact (faultRecovery V r X T e inV enough bt ht valid h (by omega) comp).1
    | cons ask qs ih =>
      have cont (u : Option (Resolution α)) := ih ((ask.val,u)::h) (by
        intro q
        rcases all q with a|a
        · rcases List.mem_cons.mp a with rfl|x
          · exact Or.inr List.mem_cons_self
          · exact Or.inl x
        · exact Or.inr (List.mem_cons_of_mem _ a))
      choose child fixed success using cont
      refine ⟨.ask ask child,?_,?_⟩
      · rw [Plan.fixed]
        exact ⟨rfl,fixed⟩
      intro T bt ht a b ha hb
      have hit : (T.filter (fun A => restrictSplit A ask.val = some (label T ask))).Nonempty := by
        simpa [Finset.Nonempty,Displays] using truth T bt ht ask
      rw [Plan.resilient]
      refine ⟨success _ T bt ht a b ?_ ?_,?_,?_⟩
      · rw [labels_cons,label_step,List.length_cons,ite_eq_left hit]
        omega
      · rw [labels_cons,List.length_cons,List.length_cons]
        omega
      · intro he c
        apply success _ T bt ht
        · rw [labels_cons,label_step,List.length_cons]
          omega
        · rw [labels_cons,List.length_cons,List.length_cons]
          omega
      · intro hz
        apply success _ T bt ht
        · exact ha
        · rw [labels_none,List.length_cons]
          omega
  obtain ⟨p,fixed,success⟩ := aux univ.toList [] (by simp)
  exact ⟨univ.toList,p,nodup_toList _,by simp,fixed,
    fun T bt ht => success T bt ht e z (by simp [labels]) (by simp [labels])⟩

/-- Full quartet access supplies the witnesses needed for the adaptive budget. -/
theorem universalFaultPlan {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (e z : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (valid : ∀ A ∈ X, ValidSplit V r A)
    (room : 2*e + z + 1 ≤ V.card - 3) :
    let S := V.powersetCard 4
    ∃ (label : Finset (Split α) → ↥S → Resolution α)
      (p : Plan (Finset (Split α)) ↥S (Option (Resolution α))),
      (∀ T, BinarySystem V r T → T ⊆ X → ∀ q : ↥S, Displays T (q.val,label T q)) ∧
      p.fresh univ ∧ p.budget ((X.card - (V.card-3))*(e+1) + e + z) ∧
      ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z := by
  intro S
  have total (T : Finset (Split α)) (q : ↥S) :
      ∃ u, BinarySystem V r T → Displays T (q.val,u) := by
    by_cases hT : BinarySystem V r T
    · obtain ⟨sub,size⟩ := mem_powersetCard.mp q.property
      obtain ⟨u,hu⟩ := totalResolution V r T inV hT q.val sub size
      exact ⟨u,fun _ => hu⟩
    exact ⟨∅,fun h => (hT h).elim⟩
  choose label ok using total
  obtain ⟨p,fresh,budget,robust⟩ := faultPlan V r X S e z inV enough valid
    (fun A ha B hb c => room.trans (manyWitnesses V r A B inV (valid A ha) (valid B hb) c))
    label (fun T h _ q => ok T q h)
  exact ⟨label,p,fun T h _ q => ok T q h,fresh,budget,robust⟩

end SparseQuest
