module
public import FiniteProfile
public import PhysicalClones

@[expose] public section
namespace QuartetPenalty
open Finset

def sourceMargin {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (x y:Fin n):ℤ:=
  ∑i,if V i x<V i y then 1 else -1

theorem source_cast {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (x y:Fin n):
    (sourceMargin V x y:ℚ)=ballotMargin V x y :=by simp [sourceMargin,ballotMargin,Int.cast_ite]

abbrev Coarse (n:ℕ):=Fin (n*n+n)
def correction {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (e:Coarse n×Coarse n):ℤ:=
  Fin.addCases (fun j:Fin (n*n)=>Fin.addCases (fun _:Fin (n*n)=>0) (fun x:Fin n=>-adjust (flag n x) j.val) e.2)
    (fun x:Fin n=>Fin.addCases (fun _:Fin (n*n)=>0) (fun y:Fin n=>sourceMargin V x y) e.2) e.1

def typeProfile {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) :=
  calibratedProfile (n*n) B (correction V)

def copies {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)):ℕ:=
  ∑i,(typeProfile B V i).copies

theorem type_loss {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (x y:Coarse n) (xy:x<y) (p:ℚ) (u v:ℤ):
    (∑i,(typeProfile B V i).vote p x y u v)=
    price (copies B V) p (if y.val<n*n then (B:ℚ)+(correction V (x,y):ℚ) else (correction V (x,y):ℚ)) u v :=by
  rw [profile_price,←Int.cast_sum,show (∑i,(typeProfile B V i).margin x y)=_ from calibrated_margin _ B _ x y xy]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_ite,Int.cast_natCast,Int.cast_zero,copies,Nat.cast_sum]
  by_cases h:y.val<n*n <;> simp [h]

/-- Each physical item has a coarse type and a unique index within that type.
For ordinary candidates the index is zero. -/
abbrev Item (n M:ℕ):= (Fin (n*n)×Fin M) ⊕ Fin n

def coarse {n M:ℕ}: Item n M→Coarse n
  | .inl (j,_)=>Fin.castAdd n j
  | .inr x=>Fin.natAdd (n*n) x

def cloneIndex {n M:ℕ} (positive:0<M): Item n M→Fin M
  | .inl (_,c)=>c
  | .inr _=>⟨0,positive⟩

def liftOrder {n M:ℕ} (positive:0<M) (order:Coarse n→ℤ) (rev:Bool) (x:Item n M):ℤ:=
  cloneCode (order (coarse x)) (cloneIndex positive x) rev

theorem liftOrder_injective {n M:ℕ} (hM:0<M) (order:Coarse n→ℤ) (hi:Function.Injective order) (r:Bool):
    Function.Injective (liftOrder hM order r):=by
  intro x y eq
  have same:coarse x=coarse y := by
    by_contra! ne
    rcases lt_or_gt_of_ne (hi.ne ne) with l|g
    · exact (ne_of_lt (clone_code_lt _ _ l _ _ r)) eq
    · exact (ne_of_gt (clone_code_lt _ _ g _ _ r)) eq
  have index:cloneIndex hM x=cloneIndex hM y:=by
    unfold liftOrder at eq
    rw [same] at eq
    apply Fin.ext
    cases r <;> simpa [cloneCode] using eq
  cases x with
  | inl x=>
    cases y with
    | inl y=>obtain ⟨j,c⟩:=x;obtain ⟨k,d⟩:=y
             have jk:j=k:=Fin.ext (congrArg (fun z:Coarse n=>z.val) same);have cd:c=d:=index;simp [jk,cd]
    | inr y=>have vals:=congrArg Fin.val same;simp [coarse] at vals;omega
  | inr x=>
    cases y with
    | inl y=>have vals:=congrArg Fin.val same;simp [coarse] at vals;omega
    | inr y=>have vals:=congrArg Fin.val same;simp [coarse] at vals;exact congrArg Sum.inr (Fin.ext vals)

def liftedLoss {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ) (x y:Item n M) (u v:ℤ):ℚ:=
  ∑i,(let P:=typeProfile B V i
      let cost (g:Coarse n→ℤ) (rev:Bool):=pairCost p (decide (liftOrder hM g rev x<liftOrder hM g rev y)) u v
      (P.copies:ℚ)*(cost P.first false+cost P.first true+cost P.second false+cost P.second true))

theorem lift_cross {n M:ℕ} (hM:0<M) (g:Coarse n→ℤ) (strict:Function.Injective g)
    (x y:Item n M) (xy:coarse x≠coarse y) (r:Bool):
    liftOrder hM g r x<liftOrder hM g r y ↔ g (coarse x)<g (coarse y) := by
  rcases lt_or_gt_of_ne (strict.ne xy) with h|h
  · exact iff_of_true (clone_code_lt _ _ h _ _ r) h
  · exact iff_of_false (not_lt_of_gt (clone_code_lt _ _ h _ _ r)) (not_lt_of_gt h)

theorem lifted_cross_price {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ)
    (x y:Item n M) (xy:coarse x<coarse y) (u v:ℤ):
    liftedLoss hM B V p x y u v=2*price (copies B V) p
    (if (coarse y).val<n*n then (B:ℚ)+correction V (coarse x,coarse y) else correction V (coarse x,coarse y)) u v :=by
  rw [←type_loss _ _ _ _ xy];unfold liftedLoss
  rw [mul_sum];apply sum_congr rfl;intro i _
  dsimp only
  simp_rw [lift_cross hM _ (typeProfile B V i).first_strict x y xy.ne,
    lift_cross hM _ (typeProfile B V i).second_strict x y xy.ne]
  unfold PairedBallot.vote;ring

theorem lifted_same_price {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ)
    (j:Fin (n*n)) (c d:Fin M) (cd:c<d) (u v:ℤ):
    liftedLoss hM B V p (.inl (j,c)) (.inl (j,d)) u v=2*price (copies B V) p 0 u v :=by
  unfold liftedLoss
  have localPair (g:Coarse n→ℤ) :=
    clone_same_type (g (Fin.castAdd n j)) c d cd
  dsimp only [liftOrder,coarse,cloneIndex]
  simp only [(localPair _).1,not_lt_of_gt (localPair _).2,decide_true,decide_false,pairCost,comparison]
  unfold copies price
  split_ifs <;> simp [record,Nat.cast_sum] <;> ring_nf <;> simp [Finset.sum_mul,Finset.mul_sum]

/-- Actual physical ranks from a weak solution. -/
def itemRank {n M:ℕ} (a:Fin (n*n)→Fin M→ℤ) (v:Fin n→ℤ):Item n M→ℤ
  | .inl (j,c)=>a j c
  | .inr x=>v x

/-- The four disjoint classes of unordered physical pairs. The physical ballot
loss above uses all 4F input strict orders, counted with their multiplicities. -/
def physicalScore {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ) (a:Fin (n*n)→Fin M→ℤ) (v:Fin n→ℤ):ℚ:=
  let score (x y:Item n M):=liftedLoss hM B V p x y (itemRank a v x) (itemRank a v y)
  (∑x:Fin n,∑j:Fin (n*n),∑c:Fin M,score (.inl (j,c)) (.inr x))+
    (∑e∈pairs (n*n),∑c:Fin M,∑d:Fin M,score (.inl (e.1,c)) (.inl (e.2,d)))+
    (∑j:Fin (n*n),∑e∈pairs M,score (.inl (j,e.1)) (.inl (j,e.2)))+
    (∑e∈pairs n,score (.inr e.1) (.inr e.2))

theorem price_swap (F p d:ℚ) (x y:ℤ):price F p (-d) y x=price F p d x y:=by
  unfold price;split_ifs <;> first | omega | ring

set_option maxHeartbeats 3000000 in
theorem physical_score_eq {n m M:ℕ} (hM:0<M) (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ)
    (a:Fin (n*n)→Fin M→ℤ) (v:Fin n→ℤ):
    physicalScore hM B V p a v=2*expanded (copies B V) p B (ballotMargin V) a v :=by
  have cs (x:Fin n) (j:Fin (n*n)) (c:Fin M):
      liftedLoss hM B V p (.inl (j,c)) (.inr x) (a j c) (v x)=
        2*price (copies B V) p (adjust (flag n x) j.val) (v x) (a j c):=by
    have inc:coarse (.inl (j,c))<coarse (.inr x : Item n M):=by change j.val<n*n+x.val;omega
    rw [lifted_cross_price _ _ _ _ _ _ inc];simp [coarse,correction,price_swap]
  have ss (e:Fin (n*n)×Fin (n*n)) (he:e∈pairs (n*n)) (c d:Fin M):
      liftedLoss hM B V p (.inl (e.1,c)) (.inl (e.2,d)) (a e.1 c) (a e.2 d)=
        2*price (copies B V) p B (a e.1 c) (a e.2 d):=by
    have inc:coarse (.inl (e.1,c))<coarse (.inl (e.2,d)) :=(mem_filter.mp he).2
    rw [lifted_cross_price _ _ _ _ _ _ inc];simp [coarse,correction,e.2.isLt]
  have vv (e:Fin n×Fin n) (he:e∈pairs n):
      liftedLoss hM B V p (.inr e.1) (.inr e.2) (v e.1) (v e.2)=
        2*price (copies B V) p (ballotMargin V e.1 e.2) (v e.1) (v e.2):=by
    have inc:coarse (.inr e.1 : Item n M)<coarse (.inr e.2 : Item n M):=by
      change n*n+e.1.val<n*n+e.2.val;exact Nat.add_lt_add_left (mem_filter.mp he).2 _
    rw [lifted_cross_price _ _ _ _ _ _ inc];simp [coarse,correction,source_cast]
  unfold physicalScore expanded itemPrice;dsimp only [itemRank]
  simp only [mul_add,mul_sum,cs]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) rfl ?_) ?_) (sum_congr rfl vv)
  · apply sum_congr rfl;intro e he; simp only [ss _ he]
  · apply sum_congr rfl;intro j _;apply sum_congr rfl;intro e he; exact lifted_same_price _ _ _ _ _ _ _ (mem_filter.mp he).2 _ _

end QuartetPenalty
