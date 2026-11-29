module
public import Strictification

@[expose] public section
namespace QuartetPenalty
open Finset

def itemPrice {n:ℕ} (F p:ℚ) (d:Fin n→Fin n→ℚ) (v:Fin n→ℤ) :=
  ∑z∈pairs n,price F p (d z.1 z.2) (v z.1) (v z.2)

def grouped {n:ℕ} (F p b M:ℚ) (d:Fin n→Fin n→ℚ) (a:Fin (n*n)→ℤ) (v:Fin n→ℤ) :=
  M^2*anchorPrice (n*n) F p b a + M*(∑x,slotCost F p a x (v x)) + itemPrice F p d v

def overhead (n:ℕ) (F p b M:ℚ) :=
  M^2*anchorBase (n*n) F b + M*(∑x:Fin n,floorMenu n x F p)

def numeric {n:ℕ} (j:Fin n):ℤ:=j.val

theorem numeric_sorted (n:ℕ):StrictMono (@numeric n):=by intro x y h;unfold numeric;exact_mod_cast h

def ranked {n:ℕ} (ord:Equiv.Perm (Fin n)) (x:Fin n):ℤ:=(ord x).val

def occupied {n:ℕ} (ord:Equiv.Perm (Fin n)) (x:Fin n):ℤ:=privateSlot ord x

theorem grouped_realize {n:ℕ} (F p b M:ℚ) (d:Fin n→Fin n→ℚ) (ord:Equiv.Perm (Fin n)) :
    grouped F p b M d numeric (occupied ord)=overhead n F p b M+itemPrice F p d (ranked ord) := by
  have menu (x:Fin n):slotCost F p numeric x (occupied ord x)=floorMenu n x F p := by
    let j:Fin (n*n):=⟨privateSlot ord x,privateSlot_lt ord x⟩
    change slotCost F p numeric x (numeric j)=_
    rw [attached_cost _ _ _ (numeric_sorted _)];simp [flag,j,privateSlot_owner]
  have same (x y:Fin n):occupied ord x<occupied ord y ↔ ranked ord x<ranked ord y := by
    unfold occupied ranked
    simpa using privateSlot_order ord x y
  simp only [grouped,overhead,anchor_sorted _ _ _ _ _ (numeric_sorted _),menu,itemPrice,price,same]

def lowerPositions {n:ℕ} (v:Fin n→ℤ) (x:Fin n):=univ.filter (fun y=>v y<v x)

theorem position_lt {n:ℕ} (v:Fin n→ℤ) (x:Fin n): (lowerPositions v x).card<n := by
  have h:lowerPositions v x ⊂ univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq=>?_⟩
    have bad:x∈lowerPositions v x:=by rw [eq];simp
    simp [lowerPositions] at bad
  simpa using card_lt_card h

theorem position_mono {n:ℕ} (v:Fin n→ℤ) (x y:Fin n) (h:v x<v y):
    (lowerPositions v x).card<(lowerPositions v y).card:=by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha=>mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ha).2 h⟩,fun eq=>?_⟩
  have xy:x∈lowerPositions v y:=mem_filter.mpr ⟨mem_univ _,h⟩
  rw [←eq] at xy;simp [lowerPositions] at xy

noncomputable def compress {n:ℕ} (v:Fin n→ℤ) (hi:Function.Injective v):Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x=>⟨(lowerPositions v x).card,position_lt v x⟩)
    (Finite.injective_iff_bijective.mp (by
      intro x y eq
      have hv:(lowerPositions v x).card=(lowerPositions v y).card:=congrArg Fin.val eq
      apply hi
      rcases lt_trichotomy (v x) (v y) with l|l|l
      · have:=position_mono v x y l;omega
      · exact l
      · have:=position_mono v y x l;omega))

theorem compress_lt {n:ℕ} (v:Fin n→ℤ) (hi:Function.Injective v) (x y:Fin n):
    ranked (compress v hi) x<ranked (compress v hi) y ↔ v x<v y := by
  change ((lowerPositions v x).card:ℤ)<(lowerPositions v y).card ↔ _
  constructor
  · intro h;rcases lt_trichotomy (v x) (v y) with l|e|g
    · exact l
    · obtain rfl:=hi e;omega
    · have:=position_mono v y x g;omega
  · intro h;exact_mod_cast position_mono v x y h

theorem item_bounds {n:ℕ} (F p:ℚ) (d:Fin n→Fin n→ℚ) (v:Fin n→ℤ)
    (hF:0≤F) (hp:0≤p) (hP:p≤1) (hd:∀x y,|d x y|≤F):
    0 ≤ itemPrice F p d v ∧ itemPrice F p d v≤2*F*(pairs n).card:=by
  constructor
  · exact sum_nonneg (fun z _=>(price_bounds F p _ hF hp hP (hd _ _) _ _).1)
  · calc
      _ ≤ ∑_z∈pairs n,2*F := sum_le_sum (fun z _=>(price_bounds F p _ hF hp hP (hd _ _) _ _).2)
      _ = _ := by simp;ring

theorem variable_bounds {n:ℕ} (F p:ℚ) (a:Fin (n*n)→ℤ) (v:Fin n→ℤ)
    (large:(n*n:ℕ)≤F) (hp:0≤p) (hP:p≤1) :
    0≤(∑x,slotCost F p a x (v x)) ∧ (∑x,slotCost F p a x (v x))≤2*F*n*(n*n:ℕ):=by
  have hF:0≤F:=le_trans (Nat.cast_nonneg _) large
  have each (x:Fin n) (j:Fin (n*n)):=by
    have flags (k:ℕ):flag n x k=0 ∨ flag n x k=1:=by unfold flag;split <;> simp
    have h:=adjust_bound (flag n x) flags j.val
    have hab:(|(adjust (flag n x) j.val:ℚ)|≤j.val):=by exact_mod_cast h
    exact price_bounds F p _ hF hp hP (hab.trans ((by exact_mod_cast j.isLt.le : (j.val:ℚ)≤(n*n:ℕ)).trans large)) (v x) (a j)
  constructor
  · exact sum_nonneg fun x _=>sum_nonneg fun j _=>(each x j).1
  · calc
      _≤∑_x:Fin n,∑_j:Fin (n*n),2*F:=sum_le_sum fun x _=>sum_le_sum fun j _=>(each x j).2
      _=_:=by simp;ring

/-- Every grouped weak placement is dominated by a placement of a strict
source permutation, including placements with coincident or inverted slots. -/
theorem grouped_normalize {n:ℕ} (F p b M:ℚ) (d:Fin n→Fin n→ℚ)
    (hp:0≤p) (hP:p≤1) (large:(n*n:ℕ)≤F) (hd:∀x y,|d x y|≤F)
    (room:(n*n:ℕ)+1 ≤ F-2*p*F) (rev:1≤2*b) (tie:1≤2*p*F-(F-b))
    (positive:1≤M) (dominates:2*F*n*(n*n:ℕ)+2*F*(pairs n).card<M)
    (a:Fin (n*n)→ℤ) (v:Fin n→ℤ) :
    ∃ord:Equiv.Perm (Fin n),overhead n F p b M+itemPrice F p d (ranked ord)≤grouped F p b M d a v := by
  let o:Equiv.Perm (Fin n):=Equiv.refl _
  have hF:0≤F:=le_trans (Nat.cast_nonneg _) large
  have ci:=item_bounds F p d v hF hp hP hd
  have co:=item_bounds F p d (occupied o) hF hp hP hd
  have cr:=item_bounds F p d (ranked o) hF hp hP hd
  have ui:=variable_bounds F p a v large hp hP
  have uo:=variable_bounds F p numeric (occupied o) large hp hP
  have m0:0≤M:=by linarith
  have u0:0≤2*F*n*(n*n:ℕ):=by positivity
  have c0:0≤2*F*(pairs n).card:=by positivity
  by_cases sorted:StrictMono a
  · have ac:=anchor_sorted _ F p b a sorted
    have floorBound (x:Fin n):=menu_lower F p room a sorted x (v x)
    have floors:=sum_le_sum (s:=univ) (fun x _=>(floorBound x).1)
    by_cases allGood:∀x:Fin n, ∃j:Fin (n*n),v x=a j ∧ j.val%n=x.val
    · have inject:Function.Injective v:=by
        intro x y eq; obtain ⟨j,jv,jo⟩:=allGood x;obtain ⟨k,kv,ko⟩:=allGood y
        have jk:j=k:=sorted.injective (jv.symm.trans (eq.trans kv))
        subst k;exact Fin.ext (jo.symm.trans ko)
      refine ⟨compress v inject,?_⟩
      have ic:itemPrice F p d (ranked (compress v inject))=itemPrice F p d v := by
        simp only [itemPrice,price,compress_lt]
      unfold grouped overhead;rw [ac,ic];gcongr
    · push Not at allGood
      obtain ⟨x,bad⟩:=allGood
      have bad':¬∃j:Fin (n*n),v x=a j ∧ j.val%n=x.val:=by simpa using bad
      have one:1≤slotCost F p a x (v x)-floorMenu n x F p:=by linarith only [(floorBound x).2 bad']
      have gap:=one.trans (single_le_sum (f:=fun y=>slotCost F p a y (v y)-floorMenu n y F p)
        (fun y _=>sub_nonneg.mpr (floorBound y).1) (mem_univ x))
      rw [sum_sub_distrib] at gap
      refine ⟨o,?_⟩
      unfold grouped overhead;rw [ac]
      nlinarith only [mul_nonneg m0 (sub_nonneg.mpr gap),cr.2,ci.1,dominates,u0]
  · have wrong:=anchor_wrong _ F p b a sorted rev tie
    refine ⟨o,?_⟩
    rw [←grouped_realize]
    unfold grouped;rw [anchor_sorted _ _ _ _ _ (numeric_sorted _)]
    nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr wrong),mul_nonneg m0 ui.1,ci.1,
      mul_nonneg m0 (sub_nonneg.mpr uo.2),co.2,mul_nonneg m0 (sub_nonneg.mpr dominates.le),
      mul_nonneg (sub_nonneg.mpr positive) c0]

/-- Signed margin from the actual source strict ballots. -/
def ballotMargin {n m:ℕ} (votes:Fin m→Equiv.Perm (Fin n)) (x y:Fin n):ℚ:=
  ∑i,if votes i x<votes i y then (1:ℚ) else -1

def mistakes {n m:ℕ} (votes:Fin m→Equiv.Perm (Fin n)) (ord:Equiv.Perm (Fin n)) :=
  ∑e∈pairs n,∑i:Fin m,if (votes i e.1<votes i e.2) ↔ (ord e.1<ord e.2) then (0:ℚ) else 1

theorem margin_bounded {n m:ℕ} (votes:Fin m→Equiv.Perm (Fin n)) (x y:Fin n):
    |ballotMargin votes x y|≤m := by
  unfold ballotMargin
  grw [abs_sum_le_sum_abs]
  simp [apply_ite abs]

theorem source_price {n m:ℕ} (F p:ℚ) (votes:Fin m→Equiv.Perm (Fin n)) (ord:Equiv.Perm (Fin n)) :
    itemPrice F p (ballotMargin votes) (ranked ord)=(pairs n).card*(F-m)+2*mistakes votes ord := by
  unfold itemPrice mistakes
  rw [mul_sum,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_congr rfl; intro e he
  have ne:=ord.injective.ne (ne_of_lt (mem_filter.mp he).2)
  have mconst:(m:ℚ)=∑_i:Fin m,(1:ℚ):=by simp
  rcases lt_or_gt_of_ne ne with l|g
  · have lr:ranked ord e.1<ranked ord e.2:=by unfold ranked;exact_mod_cast l
    simp only [price,lr,ite_true,ballotMargin,l,iff_true]
    rw [mconst,mul_sum]; ring_nf
    rw [←Finset.sum_mul]
    have eq:(∑i:Fin m,if votes i e.1<votes i e.2 then (1:ℚ) else -1)=
        (∑_i:Fin m,(1:ℚ))-2*(∑i:Fin m,if votes i e.1<votes i e.2 then (0:ℚ) else 1):=by
      rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _;split_ifs <;> norm_num
    linarith
  · have gr:ranked ord e.2<ranked ord e.1:=by unfold ranked;exact_mod_cast g
    simp only [price,not_lt_of_gt gr,gr,ite_false,ite_true,ballotMargin,not_lt_of_gt g,iff_false]
    rw [mconst]
    have eq:(∑i:Fin m,if votes i e.1<votes i e.2 then (1:ℚ) else -1)=
        2*(∑i:Fin m,if ¬ votes i e.1<votes i e.2 then (0:ℚ) else 1)-(∑_i:Fin m,(1:ℚ)):=by
      rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _;split_ifs <;> norm_num
    linarith

theorem grouped_threshold {n m:ℕ} (F p b M K:ℚ) (votes:Fin m→Equiv.Perm (Fin n))
    (hp:0≤p) (hP:p≤1) (large:(n*n:ℕ)≤F) (hm:(m:ℚ)≤F)
    (room:(n*n:ℕ)+1 ≤ F-2*p*F) (rev:1≤2*b) (tie:1≤2*p*F-(F-b))
    (positive:1≤M) (dominates:2*F*n*(n*n:ℕ)+2*F*(pairs n).card<M) :
    (∃a v,grouped F p b M (ballotMargin votes) a v≤overhead n F p b M+(pairs n).card*(F-m)+2*K) ↔
    ∃ord,mistakes votes ord≤K := by
  constructor
  · rintro ⟨a,v,le⟩;obtain ⟨ord,better⟩:=grouped_normalize F p b M _ hp hP large
      (fun x y=>(margin_bounded votes x y).trans hm) room rev tie positive dominates a v
    refine ⟨ord,?_⟩;rw [source_price] at better;linarith only [better,le]
  · rintro ⟨ord,le⟩;refine ⟨numeric,occupied ord,?_⟩
    rw [grouped_realize,source_price];linarith

end QuartetPenalty
