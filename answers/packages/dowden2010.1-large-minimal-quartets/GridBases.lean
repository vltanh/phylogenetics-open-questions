import GridTree

/-! Kernel-checked bases for the two-block construction. Every split is an actual Boolean
    function on Fin n. The uniqueness checker quantifies over all such functions as possible
    separators, including the splits of unresolved competitors. -/
namespace LargeMinimalQuartets.Grid
namespace Bases

private instance sideDec (n : Nat) : DecidableEq (Side (Fin n)) := fun s t =>
  if h : ∀ i, s i = t i then isTrue (funext h)
  else isFalse (fun e => h (fun i => congrFun e i))

private def allSides : (n : Nat) → List (Side (Fin n))
  | 0 => [Fin.elim0]
  | n+1 => [false,true].flatMap (fun b => (allSides n).map (fun t => Fin.cases b t))

private theorem allSides_complete (n : Nat) (s : Side (Fin n)) : s ∈ allSides n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext (fun x => x.elim0))
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨s 0,by cases s 0 <;> simp,List.mem_map.mpr ⟨fun i => s i.succ,ih _,?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private def basic (n : Nat) : List (Side (Fin n)) :=
  [fun _ => false,fun _ => true] ++ List.ofFn (fun i : Fin n => singleton i) ++
    List.ofFn (fun i : Fin n => flip (singleton i))

private def rows {n : Nat} (extra : List (Side (Fin n))) := basic n ++ extra ++ extra.map flip
private def model {n : Nat} (L : List (Side (Fin n))) : Splits (Fin n) := fun s => s ∈ L

private theorem basic_present {n : Nat} {T : Splits (Fin n)} (h : IsTree T)
    {s : Side (Fin n)} (hs : s ∈ basic n) : T s := by
  simp only [basic,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn] at hs
  rcases hs with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact h.empty
  · exact h.flip _ h.empty
  · exact h.single i
  · exact h.flip _ (h.single i)

private def fits {n : Nat} (s t : Side (Fin n)) : Prop :=
  ∀ a b c d, Separates s a b c d → t a ≠ t b → t c ≠ t d → False

private instance sepDec {X : Type} (s : Side X) (a b c d : X) : Decidable (Separates s a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

-- A pair of splits conflicts exactly when the four Boolean pairs are all realized.
-- This decision procedure examines at most 4n values instead of n^4 tuples.
private def cross {n : Nat} (s t : Side (Fin n)) : Prop :=
  ∀ i j : Bool, ∃ x ∈ List.ofFn (fun k : Fin n => k), s x = i ∧ t x = j

private theorem fits_iff {n : Nat} (s t : Side (Fin n)) : fits s t ↔ ¬cross s t := by
  constructor
  · intro ok bad
    obtain ⟨a,_,sa,ta⟩ := bad false false
    obtain ⟨b,_,sb,tb⟩ := bad false true
    obtain ⟨c,_,sc,tc⟩ := bad true false
    obtain ⟨d,_,sd,td⟩ := bad true true
    exact ok a b c d (by simp [Separates,sa,sb,sc,sd]) (by simp [ta,tb]) (by simp [tc,td])
  · intro absent a b c d sep ab cd
    apply absent
    intro i j
    obtain ⟨ss,tt,st⟩ := sep
    have all (z : Fin n) : z ∈ List.ofFn (fun k : Fin n => k) := List.mem_ofFn.mpr ⟨z,rfl⟩
    by_cases ast : s a = i
    · by_cases atj : t a = j
      · exact ⟨a,all _,ast,atj⟩
      · exact ⟨b,all _,ss ▸ ast,by cases e₁ : t a <;> cases e₂ : t b <;> cases j <;> simp_all⟩
    · have cst : s c = i := by cases e₁ : s a <;> cases e₂ : s c <;> cases i <;> simp_all
      by_cases ctj : t c = j
      · exact ⟨c,all _,cst,ctj⟩
      · exact ⟨d,all _,tt ▸ cst,by cases e₁ : t c <;> cases e₂ : t d <;> cases j <;> simp_all⟩

private instance fitsDec {n : Nat} (s t : Side (Fin n)) : Decidable (fits s t) := by
  haveI : Decidable (cross s t) := by unfold cross; infer_instance
  exact decidable_of_iff (¬cross s t) (fits_iff s t).symm

private def checkedTree {n : Nat} (L : List (Side (Fin n))) : Prop :=
  (∀ s ∈ L, ∀ t ∈ L, fits s t) ∧ (∀ s ∈ L, flip s ∈ L) ∧
  (fun _ => false) ∈ L ∧ ∀ i : Fin n, singleton i ∈ L

private instance treeDec {n : Nat} (L : List (Side (Fin n))) : Decidable (checkedTree L) := by
  unfold checkedTree; infer_instance

private theorem tree_sound {n : Nat} {L : List (Side (Fin n))} (h : checkedTree L) :
    IsTree (model L) := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

private def witnessed {n : Nat} (L : List (Side (Fin n))) (q : Quartet (Fin n)) :=
  ∃ s ∈ L, Separates s q.a q.b q.c q.d

private instance witnessedDec {n : Nat} (L : List (Side (Fin n))) (q : Quartet (Fin n)) :
    Decidable (witnessed L q) := by unfold witnessed; infer_instance

private def forces {n : Nat} (L : List (Side (Fin n))) :
    List (Quartet (Fin n)) → List (Side (Fin n)) → Prop
  | [], used =>
    (∀ t ∈ L, t ∈ basic n ∨ t ∈ used ∨ flip t ∈ used) ∧
    (∀ s ∈ allSides n, (∀ t ∈ used, fits t s) → s ∈ L)
  | q::rest, used =>
    ∀ s ∈ allSides n, Separates s q.a q.b q.c q.d →
      (∀ t ∈ used, fits t s) → forces L rest (s::used)

private instance forcesDec {n : Nat} (L : List (Side (Fin n))) :
    ∀ Q used, Decidable (forces L Q used)
  | [], used => by unfold forces; infer_instance
  | q::rest, used => by
    unfold forces
    haveI rec (s : Side (Fin n)) := forcesDec L rest (s::used)
    infer_instance

private theorem forces_sound {n : Nat} {L : List (Side (Fin n))} {U : Splits (Fin n)}
    (hu : IsTree U) (Q : List (Quartet (Fin n))) (actual : ∀ q ∈ Q, Shows U q)
    (used : List (Side (Fin n))) (old : ∀ s ∈ used, U s) (f : forces L Q used) : U = model L := by
  induction Q generalizing used with
  | nil =>
    funext s
    apply propext
    constructor
    · intro hs
      exact f.2 s (allSides_complete n s) (fun t ht => hu.compatible t (old t ht) s hs)
    · intro hs
      rcases f.1 s hs with base | mem | opposite
      · exact basic_present hu base
      · exact old s mem
      · have twice : flip (flip s) = s := by funext x; simp [flip]
        exact twice ▸ hu.flip _ (old _ opposite)
  | cons q rest ih =>
    obtain ⟨s,hs,sep⟩ := actual q (by simp)
    refine ih (fun x hx => actual x (by simp [hx])) (s::used) ?_
      (f s (allSides_complete n s) sep (fun t ht => hu.compatible t (old t ht) s hs))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact hs
    · exact old x mem

private def checked {n : Nat} (Q : List (Quartet (Fin n))) (L : List (Side (Fin n)))
    (rivals : List (List (Side (Fin n)))) :=
  Q.Nodup ∧ checkedTree L ∧ (∀ q ∈ Q, witnessed L q) ∧ forces L Q [] ∧
  ∀ q ∈ Q, ∃ R ∈ rivals, checkedTree R ∧ ¬witnessed R q ∧
    ∀ t ∈ Q, t ≠ q → witnessed R t

private instance checkedDec {n : Nat} (Q : List (Quartet (Fin n))) (L : List (Side (Fin n)))
    (rivals : List (List (Side (Fin n)))) : Decidable (checked Q L rivals) := by
  unfold checked; infer_instance

private theorem checked_sound {n : Nat} {Q : List (Quartet (Fin n))} {L : List (Side (Fin n))}
    {rivals : List (List (Side (Fin n)))} (h : checked Q L rivals) : Minimal Q (model L) := by
  rcases h with ⟨nodup,tree,display,force,privateWitness⟩
  refine ⟨nodup,⟨tree_sound tree,display,fun U hu shows => forces_sound hu Q shows []
    (fun _ h => False.elim (List.not_mem_nil h)) force⟩,?_⟩
  intro q hq
  obtain ⟨R,_,ht,miss,keep⟩ := privateWitness q hq
  exact ⟨model R,tree_sound ht,miss,keep⟩

private def linearOrder (n : Nat) (hn : 3 ≤ n) : Order (Fin n) where
  atPos i := if h : i < n then ⟨i,h⟩ else ⟨0,by omega⟩
  last := n-1
  long := by omega
  onto x := ⟨x.val,by have := x.isLt; omega,by simp [x.isLt]⟩
  injective i hi j hj eq := by
    have values := congrArg Fin.val eq
    simpa [show i < n by omega,show j < n by omega] using values

private def cut (n k : Nat) : Side (Fin n) := fun i => decide (i.val < k)

private theorem cater {n : Nat} (hn : 3 ≤ n) (L : List (Side (Fin n))) (ht : checkedTree L)
    (prefixes : ∀ k : Fin n, 1 ≤ k.val → cut n k.val ∈ L) :
    Caterpillar (linearOrder n hn) (model L) := by
  refine ⟨tree_sound ht,?_⟩
  intro k low high
  change k ≤ n-1 at high
  refine ⟨cut n k,prefixes ⟨k,by omega⟩ low,?_⟩
  intro i hi
  change i ≤ n-1 at hi
  simp [cut,linearOrder,show i < n by omega]

private instance validDec {n : Nat} (q : Quartet (Fin n)) : Decidable q.Distinct := by
  unfold Quartet.Distinct; infer_instance

private theorem seed {n m : Nat} (hn : 3 ≤ n) (Q : List (Quartet (Fin n)))
    (extra : List (Side (Fin n))) (rivals : List (List (Side (Fin n))))
    (count : Q.length = m) (cert : checked Q (rows extra) rivals)
    (pre : ∀ k : Fin n, 1 ≤ k.val → cut n k.val ∈ rows extra)
    (valid : ∀ q ∈ Q, q.Distinct) : Realized n m := by
  refine ⟨Fin n,inferInstance,linearOrder n hn,Q,model (rows extra),?_,count,checked_sound cert,
    cater hn _ cert.2.1 pre,valid⟩
  change n-1+1=n
  omega

-- The two consecutive four-sets on five leaves distinguish the two internal edges.
-- Contracting the corresponding edge supplies the private rival for each deletion.
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem three : Realized 3 0 :=
  seed (n := 3) (by decide) [] [] [] rfl (by decide) (by decide) (by decide)

theorem four : Realized 4 1 :=
  seed (n := 4) (by decide) [⟨0,1,2,3⟩] [cut 4 2] [rows []] rfl
    (by decide) (by decide) (by decide)

theorem five : Realized 5 2 :=
  seed (n := 5) (by decide) [⟨0,1,2,3⟩,⟨1,2,3,4⟩] [cut 5 2,cut 5 3]
    [rows [cut 5 3],rows [cut 5 2]] rfl (by decide) (by decide) (by decide)

end Bases
end LargeMinimalQuartets.Grid
