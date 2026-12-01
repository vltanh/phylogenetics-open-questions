module
public import AnchorTrees

@[expose] public section
namespace QuartetPenalty
open Finset
variable {n m:ℕ} {X:Type*} [DecidableEq X] [Fintype X]

/-- One comparison per supplied unordered pair, in a fixed orientation. -/
def rankScore (p:ℚ) (votes:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n)) (v:Fin n→ℤ) :=
  ∑e∈edges,∑b:Fin m,pairCost p (votes b e.1 e.2) (v e.1) (v e.2)

noncomputable def sliceScore (p:ℚ) (votes:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n))
    (label:Fin n→X) (T:AnchorTree.Family X) (w z:X) :=
  ∑e∈edges,∑b:Fin m,record p (votes b e.1 e.2) (AnchorTree.outcome T w z (label e.1) (label e.2))

theorem slice_lower_weak (p:ℚ) (hp:p≤1) (votes:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n))
    (label:Fin n→X) (T:AnchorTree.Family X) (lam:AnchorTree.Laminar T) (w z:X) :
    ∃v,rankScore p votes edges v≤sliceScore p votes edges label T w z := by
  exact ⟨fun x=>AnchorTree.rank T w z (label x),sum_le_sum fun _ _=>sum_le_sum fun _ _=>
    AnchorTree.weak_projection hp _ T lam w z _ _⟩

/-- Ascending/descending tie-break by the input item's label. -/
def refineRank (v:Fin n→ℤ) (reverse:Bool) (x:Fin n):ℤ:=n*v x+(if reverse then -(x.val:ℤ) else x.val)

theorem refine_lt (v:Fin n→ℤ) (reverse:Bool) (x y:Fin n) (h:v x<v y):
    refineRank v reverse x<refineRank v reverse y:=by
  have hmul:=Int.mul_le_mul_of_nonneg_left (show v x+1≤v y by omega) (Int.natCast_nonneg n)
  cases reverse <;> simp [refineRank] <;> nlinarith only [hmul,x.isLt,y.isLt,Int.natCast_nonneg x.val,Int.natCast_nonneg y.val]

theorem refine_strict (v:Fin n→ℤ) (reverse:Bool):Function.Injective (refineRank v reverse):=by
  intro x y eq
  rcases lt_trichotomy (v x) (v y) with l|e|g
  · have:=refine_lt v reverse x y l;omega
  · cases reverse <;> simp [refineRank,e] at eq <;> exact Fin.ext eq
  · have:=refine_lt v reverse y x g;omega

theorem slice_lower_strict (p:ℚ) (hp:1≤2*p) (votes:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n))
    (diff:∀e∈edges,e.1≠e.2) (label:Fin n→X) (T:AnchorTree.Family X) (lam:AnchorTree.Laminar T) (w z:X) :
    ∃v,Function.Injective v ∧ rankScore p votes edges v≤sliceScore p votes edges label T w z := by
  let r:=fun x=>AnchorTree.rank T w z (label x)
  have localPair (x y:Fin n) (ne:x≠y) (b:Bool):
      pairCost p b (refineRank r false x) (refineRank r false y)+
      pairCost p b (refineRank r true x) (refineRank r true y)≤
      2*record p b (AnchorTree.outcome T w z (label x) (label y)):=by
    obtain ⟨up,down,tied⟩:=AnchorTree.path_projection T lam w z (label x) (label y)
    rcases lt_trichotomy (r x) (r y) with l|e|g
    · simp [pairCost,comparison,refine_lt _ _ _ _ l,up l,two_mul]
    · have eq1:r x=r y:=e
      have forward (u v:Fin n) (h:u<v) (eq:r u=r v): refineRank r false u<refineRank r false v ∧
          refineRank r true v<refineRank r true u:=by
        have uv:(u.val:ℤ)<v.val:=by exact_mod_cast h
        simp [refineRank,eq];constructor <;> omega
      rcases lt_or_gt_of_ne ne with lt|gt
      · obtain ⟨a,c⟩:=forward _ _ lt eq1
        rcases tied e with o|o <;> cases b <;> simp [pairCost,comparison,a,c,not_lt_of_gt c,o,record] <;> linarith
      · obtain ⟨a,c⟩:=forward _ _ gt eq1.symm
        rcases tied e with o|o <;> cases b <;> simp [pairCost,comparison,a,c,not_lt_of_gt a,o,record] <;> linarith
    · have a:=refine_lt r false y x g;have c:=refine_lt r true y x g
      simp [pairCost,comparison,not_lt_of_gt a,not_lt_of_gt c,a,c,down g,two_mul]
  have bound:rankScore p votes edges (refineRank r false)+rankScore p votes edges (refineRank r true)≤
      2*sliceScore p votes edges label T w z:=by
    unfold rankScore sliceScore
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum;intro e he;rw [←sum_add_distrib,mul_sum]
    exact sum_le_sum fun b _=>localPair _ _ (diff e he) _
  by_cases good:rankScore p votes edges (refineRank r false)≤sliceScore p votes edges label T w z
  · exact ⟨_,refine_strict _ _,good⟩
  · exact ⟨refineRank r true,refine_strict _ _,by linarith only [bound,not_le.mp good]⟩

omit [Fintype X] in
theorem slice_realized (p:ℚ) (votes:Fin m→Fin n→Fin n→Bool) (edges:Finset (Fin n×Fin n))
    (label:Fin n→X) (E:AnchorTree.Ends X) (ord:X→ℤ) (ordinary:∀x,label x∈E.ordinary)
    (w z:X) (hw:w∈E.left) (hz:z∈E.right) :
    sliceScore p votes edges label (AnchorTree.caterpillar E ord) w z=rankScore p votes edges (ord ∘ label) := by
  simp only [sliceScore,rankScore,Function.comp_apply,pairCost,AnchorTree.caterpillar_outcome E ord hw hz (ordinary _) (ordinary _)]

omit [DecidableEq X] [Fintype X] in
theorem all_slices_lower (W Z:Finset X) (L:ℚ) (score:X→X→ℚ) (lower:∀w∈W,∀z∈Z,L≤score w z):
    W.card*Z.card*L≤∑w∈W,∑z∈Z,score w z := by
  calc
    _=∑_w∈W,∑_z∈Z,L:=by simp;ring
    _≤_:=sum_le_sum fun w hw=>sum_le_sum fun z hz=>lower w hw z hz

/-- Exact YES/NO threshold transfer from any separated rank objective. -/
theorem amplified_threshold (rank tree K H R q:ℚ) (hH:0<H) (_quantum:0<q)
    (grid:K<rank → K+q≤rank) (small:R<H^2*q)
    (lower:H^2*rank≤tree) (upper:tree≤H^2*rank+R) :
    tree≤H^2*K+R ↔ rank≤K := by
  constructor
  · intro h;by_contra! no
    have:=mul_le_mul_of_nonneg_left (grid no) (sq_nonneg H)
    linarith only [h,lower,small,this]
  · intro h;exact upper.trans (by gcongr)

end QuartetPenalty
