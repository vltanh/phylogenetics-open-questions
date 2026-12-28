module
public import BallotIndex

@[expose] public noncomputable section
namespace QuartetPenalty
open Finset

def integralPair (p:ℚ) (b:Bool) (x y:ℤ) :ℤ :=
  if x<y then (if b then 0 else p.den) else if y<x then (if b then p.den else 0) else p.num

theorem integral_pair (p:ℚ) (b:Bool) (x y:ℤ):
    pairCost p b x y*p.den = (integralPair p b x y:ℚ):=by
  unfold pairCost comparison integralPair
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> simp [record,Rat.mul_den_eq_num]

theorem integral_score {n m:ℕ} (p:ℚ) (V:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n)) (r:Fin n→ℤ):
    ∃a:ℤ,rankScore p V edges r*p.den=(a:ℚ):=by
  refine ⟨∑e∈edges,∑i:Fin m,integralPair p (V i e.1 e.2) (r e.1) (r e.2),?_⟩
  simp [rankScore,sum_mul,integral_pair]

def quantum (p K:ℚ):ℚ:=1/((p.den:ℚ)*K.den)

theorem quantum_pos (p K:ℚ):0<quantum p K:=by
  unfold quantum;exact div_pos one_pos (mul_pos (by exact_mod_cast p.den_pos) (by exact_mod_cast K.den_pos))

theorem threshold_grid {n m:ℕ} (p K:ℚ) (V:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n)) (r:Fin n→ℤ)
    (h:K<rankScore p V edges r):K+quantum p K≤rankScore p V edges r:=by
  obtain ⟨a,eq⟩:=integral_score p V edges r
  have pd:(0:ℚ)<p.den:=by exact_mod_cast p.den_pos
  have kd:(0:ℚ)<K.den:=by exact_mod_cast K.den_pos
  have kEq:=Rat.mul_den_eq_num K
  have less:K.num*(p.den:ℤ)<a*(K.den:ℤ):=by
    have hh:=mul_lt_mul_of_pos_right h (mul_pos pd kd)
    have aeq:(K.num:ℚ)*p.den<(a:ℚ)*K.den:=calc
      _=K*((p.den:ℚ)*K.den):=by rw [←kEq];ring
      _<rankScore p V edges r*((p.den:ℚ)*K.den):=hh
      _=_:=by rw [←eq];ring
    exact_mod_cast aeq
  have gap:(K.num:ℚ)*p.den+1≤(a:ℚ)*K.den:=by exact_mod_cast Int.lt_iff_add_one_le.mp less
  unfold quantum;rw [←mul_le_mul_iff_of_pos_right (mul_pos pd kd)]
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (mul_pos pd kd))]
  calc
    _=(K.num:ℚ)*p.den+1:=by rw [←kEq];ring
    _≤_:=gap
    _=_:=by rw [←eq];ring

def lowTarget {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p K:ℚ) :=
  let B:=chooseBase V p
  let F:=copies B V
  let M:=chooseClones V p
  2*(withinBase (n*n) M F p+(overhead n F p B M+(pairs n).card*(F-m)+2*K))

theorem indexed_low {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p K:ℚ) (hp:0<p) (small:p<1/2):
    ∃hM:0<chooseClones V p,
      (∃ord,mistakes V ord≤K) ↔
      ∃r,rankScore p (fun b i j=>decide (indexedOrders hM (chooseBase V p) V b i < indexedOrders hM (chooseBase V p) V b j))
        (pairs _) r≤lowTarget V p K:=by
  obtain ⟨hM,h⟩:=strict_to_weak V p K hp small
  refine ⟨hM,?_⟩;rw [←h]
  constructor
  · rintro ⟨a,v,le⟩;refine ⟨itemRank a v ∘ (ids n _).symm,?_⟩
    rw [indexed_score];simpa [Function.comp_apply,itemRank,lowTarget] using le
  · rintro ⟨r,le⟩;rw [indexed_score] at le;exact ⟨_,_,le⟩

theorem actual_strict_cost {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ) (ord:Equiv.Perm (Fin n)):
    rankScore p (fun b i j=>decide (V b i<V b j)) (pairs n) (ranked ord)=mistakes V ord:=by
  apply sum_congr rfl;intro e he;apply sum_congr rfl;intro b _
  have ne:=ord.injective.ne (ne_of_lt (mem_filter.mp he).2)
  rcases lt_or_gt_of_ne ne with less|more
  · have lt:ranked ord e.1<ranked ord e.2:=by unfold ranked;exact_mod_cast less
    by_cases h:V b e.1<V b e.2 <;> simp [pairCost,comparison,lt,record,less,h]
  · have lt:ranked ord e.2<ranked ord e.1:=by unfold ranked;exact_mod_cast more
    by_cases h:V b e.1<V b e.2 <;> simp [pairCost,comparison,lt,record,not_lt_of_gt lt,not_lt_of_gt more,h]

theorem indexed_high {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p K:ℚ):
    (∃ord,mistakes V ord≤K) ↔
    ∃r,Function.Injective r ∧ rankScore p (fun b i j=>decide (V b i<V b j)) (pairs n) r≤K:=by
  constructor
  · rintro ⟨ord,le⟩
    refine ⟨ranked ord,(numeric_sorted _).injective.comp ord.injective,?_⟩;rwa [actual_strict_cost]
  · rintro ⟨r,inj,le⟩;refine ⟨compress r inj,?_⟩
    rw [←actual_strict_cost _ p]
    simpa only [rankScore,pairCost,comparison,compress_lt] using le

end QuartetPenalty
