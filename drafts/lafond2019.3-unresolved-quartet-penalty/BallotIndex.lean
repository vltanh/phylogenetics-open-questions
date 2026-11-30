module
public import ParameterSizes
public import CaterpillarReduction

@[expose] public noncomputable section
namespace QuartetPenalty
open Finset

def ids (n M:ℕ):Item n M≃Fin ((n*n)*M+n):=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

abbrev Voter {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)):=
  Σ i:Option (pairs (n*n+n)),Fin (typeProfile B V i).copies×Bool×Bool

def sourceOrder {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (i:Voter B V) :=
  liftOrder hM (if i.2.2.1 then (typeProfile B V i.1).first else (typeProfile B V i.1).second) i.2.2.2

theorem sourceOrder_injective {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (i:Voter B V):
    Function.Injective (sourceOrder hM B V i):=by
  apply liftOrder_injective
  split
  · exact (typeProfile B V i.1).first_strict
  · exact (typeProfile B V i.1).second_strict

abbrev voters {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)):=Fintype.card (Voter B V)

theorem voters_exact {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)):
    voters B V=4*copies B V:=by
  unfold voters Voter copies
  simp [Fintype.card_sigma,mul_comm,mul_add,mul_sum]

def indexedOrders {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (i:Fin (voters B V)) :=
  sourceOrder hM B V ((Fintype.equivFin (Voter B V)).symm i) ∘ (ids n M).symm

theorem indexed_strict {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (i:Fin (voters B V)):
    Function.Injective (indexedOrders hM B V i):=
  (sourceOrder_injective _ _ _ _).comp (ids n M).symm.injective

theorem votes_sum {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ)
    (x y:Item n M) (u v:ℤ):
    (∑b:Fin (voters B V),pairCost p (decide (indexedOrders hM B V b (ids n M x) < indexedOrders hM B V b (ids n M y))) u v)=
    liftedLoss hM B V p x y u v:=by
  simp only [indexedOrders,Function.comp_apply,Equiv.symm_apply_apply]
  rw [Fintype.sum_equiv (Fintype.equivFin (Voter B V)).symm _ (fun b=>pairCost p (decide (sourceOrder hM B V b x<sourceOrder hM B V b y)) u v) (fun _=>rfl)]
  unfold Voter sourceOrder liftedLoss
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro i _
  simp [Fintype.sum_prod_type];ring

theorem pairs_as_double {k:ℕ} (g:Fin k→Fin k→ℚ):
    (∑e∈pairs k,g e.1 e.2)=∑i,∑j,if i<j then g i j else 0:=by
  simp [pairs,sum_filter,Fintype.sum_prod_type]

private theorem cmp_cross {s n:ℕ} (x:Fin s) (y:Fin n):Fin.castAdd n x<Fin.natAdd s y:=by
  change x.val<s+y.val;omega

private theorem cmp_block {s M:ℕ} (x y:Fin s) (c d:Fin M) :
    finProdFinEquiv (x,c)<finProdFinEquiv (y,d) ↔ x<y ∨ x=y ∧ c<d:=by
  have lt {x y:Fin s} (a b:Fin M) (h:x<y):finProdFinEquiv (x,a)<finProdFinEquiv (y,b):=by
    change a.val+M*x.val<b.val+M*y.val
    have:=Nat.mul_le_mul_left M (show x.val+1≤y.val from h)
    nlinarith only [this,a.isLt,Nat.zero_le b.val]
  rcases lt_trichotomy x y with l|e|g
  · simp [l,lt _ _ l]
  · subst y;change c.val+M*x.val<d.val+M*x.val ↔ _;simp
  · simp [not_lt_of_gt g,ne_of_gt g,not_lt_of_gt (lt _ _ g)]

private theorem sum_add_index {s n:ℕ} (g:Fin (s+n)→ℚ):
    (∑i,g i)=(∑i:Fin s,g (Fin.castAdd n i))+(∑i:Fin n,g (Fin.natAdd s i)):=by
  exact Fin.sum_univ_add g

private theorem sum_prod_index {s M:ℕ} (g:Fin (s*M)→ℚ):
    (∑i,g i)=∑j:Fin s,∑c:Fin M,g (finProdFinEquiv (j,c)) := by
  rw [←Fintype.sum_equiv finProdFinEquiv (fun z=>g (finProdFinEquiv z)) g (fun _=>rfl),Fintype.sum_prod_type]

private theorem sum_of_ascending {n M:ℕ} (g:Item n M→Item n M→ℚ):
    (∑e∈pairs ((n*n)*M+n),g ((ids n M).symm e.1) ((ids n M).symm e.2))=
    (∑x:Fin n,∑j:Fin (n*n),∑c:Fin M,g (.inl (j,c)) (.inr x))+
    (∑e∈pairs (n*n),∑c:Fin M,∑d:Fin M,g (.inl (e.1,c)) (.inl (e.2,d)))+
    (∑j:Fin (n*n),∑e∈pairs M,g (.inl (j,e.1)) (.inl (j,e.2)))+
    (∑e∈pairs n,g (.inr e.1) (.inr e.2)):=by
  have cw (x y:Fin ((n*n)*M)):Fin.castAdd n x<Fin.castAdd n y ↔ x<y:=Iff.rfl
  rw [pairs_as_double (fun x y=>g ((ids n M).symm x) ((ids n M).symm y)),sum_add_index]
  simp_rw [sum_add_index (s:=(n*n)*M) (n:=n)]
  simp only [cw,Fin.natAdd_lt_natAdd_iff,cmp_cross,not_lt_of_gt (cmp_cross _ _),ite_true,ite_false,
    sum_add_distrib,sum_const_zero,zero_add,ids,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_symm,Equiv.refl_apply]
  simp_rw [sum_prod_index (s:=n*n) (M:=M)]
  simp only [Equiv.symm_apply_apply,cmp_block]
  have split (x y:Fin (n*n)) (c d:Fin M):
      (if x<y ∨ x=y ∧ c<d then g (.inl (x,c)) (.inl (y,d)) else 0)=
      (if x<y then g (.inl (x,c)) (.inl (y,d)) else 0)+
      (if x=y then if c<d then g (.inl (x,c)) (.inl (y,d)) else 0 else 0):=by
    by_cases xy:x<y <;> by_cases eq:x=y <;> simp_all
  simp only [split,sum_add_distrib]
  have one (i:Fin (n*n)) (c:Fin M) :
      (∑j:Fin (n*n),∑d:Fin M,if i=j then if c<d then g (.inl (i,c)) (.inl (j,d)) else 0 else 0)=
      ∑d:Fin M,if c<d then g (.inl (i,c)) (.inl (i,d)) else 0:=by
    rw [sum_comm];simp
  simp only [one]
  have far (i:Fin (n*n)):
      (∑c:Fin M,∑j:Fin (n*n),∑d:Fin M,if i<j then g (.inl (i,c)) (.inl (j,d)) else 0)=
      ∑j:Fin (n*n),if i<j then ∑c:Fin M,∑d:Fin M,g (.inl (i,c)) (.inl (j,d)) else 0:=by
    rw [sum_comm];apply sum_congr rfl;intro j _;split_ifs <;> simp_all
  simp only [far]
  rw [pairs_as_double (fun i j:Fin (n*n)=>∑c:Fin M,∑d:Fin M,g (.inl (i,c)) (.inl (j,d))),
    pairs_as_double (fun x y:Fin n=>g (.inr x) (.inr y))]
  have within (j:Fin (n*n)):=pairs_as_double (fun c d:Fin M=>g (.inl (j,c)) (.inl (j,d)))
  simp_rw [within]
  have mix (j:Fin (n*n)):
      (∑c:Fin M,∑x:Fin n,g (.inl (j,c)) (.inr x))=∑x:Fin n,∑c:Fin M,g (.inl (j,c)) (.inr x):=sum_comm
  rw [sum_comm (f:=fun x j=>∑c:Fin M,g (.inl (j,c)) (.inr x))]
  simp only [mix];ring

theorem indexed_score {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ)
    (r:Fin ((n*n)*M+n)→ℤ):
    rankScore p (fun b i j=>decide (indexedOrders hM B V b i < indexedOrders hM B V b j)) (pairs _) r=
    physicalScore hM B V p (fun j c=>r (ids n M (.inl (j,c)))) (fun x=>r (ids n M (.inr x))) :=by
  let g (x y:Item n M):=liftedLoss hM B V p x y (r (ids n M x)) (r (ids n M y))
  have point (i j:Fin ((n*n)*M+n)) :
      (∑b,pairCost p (decide (indexedOrders hM B V b i < indexedOrders hM B V b j)) (r i) (r j))=
      g ((ids _ _).symm i) ((ids _ _).symm j) :=by
    simpa [g] using votes_sum hM B V p ((ids _ _).symm i) ((ids _ _).symm j) (r i) (r j)
  unfold rankScore; simp only [point];exact sum_of_ascending g

end QuartetPenalty
