module
public import RankGrid
public import FiniteAnchors
public import TwoInputs

@[expose] public noncomputable section
namespace QuartetPenalty
open Finset AnchorTree FiniteAnchors

theorem mistakes_integral {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (ord:Equiv.Perm (Fin n)) :
    ∃a:ℤ,mistakes V ord=(a:ℚ):=by
  let f (e:Fin n×Fin n) (i:Fin m):ℤ:=if (V i e.1<V i e.2) ↔ (ord e.1<ord e.2) then 0 else 1
  exact ⟨∑e∈pairs n,∑i,f e i,by simp [mistakes,f,Int.cast_ite]⟩

theorem low_target_integral {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ) (K:ℕ):
    ∃z:ℤ,lowTarget V p K*p.den=(z:ℚ):=by
  let B:=chooseBase V p
  let M:=chooseClones V p
  let F:=copies B V
  let o:Equiv.Perm (Fin n):=Equiv.refl _
  have hM:0<M:=by dsimp [M,chooseClones];omega
  let v:Fin (n*n*M+n)→ℤ:=itemRank (fun j _=>numeric j) (occupied o) ∘ (ids n M).symm
  let ballots:=comparisons (indexedOrders hM B V)
  have val:rankScore p ballots (pairs _) v=lowTarget V p (mistakes V o):=by
    unfold ballots comparisons
    rw [indexed_score]
    simp only [v,Function.comp_apply,Equiv.symm_apply_apply,itemRank]
    rw [physical_score_eq,expanded_lumped,grouped_realize,source_price]
    unfold lowTarget;ring
  obtain ⟨a,ae⟩:=integral_score p ballots (pairs _) v
  obtain ⟨b,be⟩:=mistakes_integral V o
  rw [val] at ae
  refine ⟨a+4*((K:ℤ)-b)*p.den,?_⟩
  unfold lowTarget at ae ⊢;simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast]
  rw [be] at ae;linarith only [ae]

theorem gap_of_integral (D:ℕ) (pos:0<D) (a b:ℚ)
    (ia:∃z:ℤ,a*D=(z:ℚ)) (ib:∃z:ℤ,b*D=(z:ℚ)) (lt:a<b):a+1/(D:ℚ)≤b:=by
  obtain ⟨x,hx⟩:=ia;obtain ⟨y,hy⟩:=ib
  have dp:(0:ℚ)<D:=by exact_mod_cast pos
  have l:=mul_lt_mul_of_pos_right lt dp
  rw [hx,hy] at l
  have li:x<y:=by exact_mod_cast l
  have bound:(x:ℚ)+1≤y:=by exact_mod_cast Int.lt_iff_add_one_le.mp li
  rw [←mul_le_mul_iff_of_pos_right dp,add_mul,hx,hy,div_mul_cancel₀ _ dp.ne']
  exact bound

/-- For each rational 0<p<1/2 and natural K, the concrete output of the
two reductions consists of binary input phylogenies and has an arbitrary
laminar output under the threshold iff the source Kemeny instance is YES. -/
theorem low_kemeny_tree {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ) (K:ℕ) (hp:0<p) (small:p<1/2):
    let B:=chooseBase V p
    let M:=chooseClones V p
    let N:=(n*n)*M+n
    let H:=chooseH N (voters B V) p (1/(p.den:ℚ))
    ∃hM:0<M,
      (∀b,Binary (caterpillar (groups N H) (liftRank (indexedOrders hM B V b)))) ∧
      ((∃ord,mistakes V ord≤K) ↔ ∃T,Laminar T ∧ treeScore H p (indexedOrders hM B V) T≤
        threshold N (voters B V) H p (lowTarget V p K)):=by
  dsimp only
  obtain ⟨hM,source⟩:=indexed_low V p K hp small
  let orders:=indexedOrders hM (chooseBase V p) V
  have grid (r) (h:lowTarget V p K<rankScore p (comparisons orders) (pairs _) r):=
    gap_of_integral p.den p.den_pos _ _ (low_target_integral V p K) (integral_score p _ _ r) h
  refine ⟨hM,fun b=>ballot_binary _ (indexed_strict _ _ _ b),source.trans ?_⟩
  exact weak_concrete orders (indexed_strict _ _ _) p (lowTarget V p K) (1/(p.den:ℚ)) hp.le (by linarith)
    (one_div_pos.mpr (by exact_mod_cast p.den_pos)) grid

/-- At and above 1/2 the reduction preserves the number of input ballots. -/
theorem high_kemeny_tree {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ) (K:ℕ) (half:1≤2*p):
    let H:=chooseH n m p 1
    (∀b,Binary (caterpillar (groups n H) (liftRank (ranked (V b))))) ∧
    ((∃ord,mistakes V ord≤K) ↔ ∃T,Laminar T ∧ treeScore H p (fun b=>ranked (V b)) T≤
       threshold n m H p K):=by
  let orders:=fun b=>ranked (V b)
  have cmp:comparisons orders=(fun b i j=>decide (V b i<V b j)):=by
    funext b i j;unfold comparisons orders ranked;congr 1;exact propext (by norm_cast)
  have strict (b:Fin m):Function.Injective (orders b):=(numeric_sorted _).injective.comp (V b).injective
  have grid (r:Fin n→ℤ) (hi:Function.Injective r) (h:(K:ℚ)<rankScore p (comparisons orders) (pairs n) r):
      (K:ℚ)+1≤rankScore p (comparisons orders) (pairs n) r:=by
    have eq:rankScore p (comparisons orders) (pairs n) r=mistakes V (compress r hi):=by
      rw [cmp,←actual_strict_cost _ p];simp only [rankScore,pairCost,comparison,compress_lt]
    rw [eq] at h ⊢
    obtain ⟨a,ea⟩:=mistakes_integral V (compress r hi)
    rw [ea] at h ⊢
    have hi:(K:ℤ)<a:=by exact_mod_cast h
    exact_mod_cast Int.lt_iff_add_one_le.mp hi
  refine ⟨fun b=>ballot_binary _ (strict b), (indexed_high V p K).trans ?_⟩
  simpa only [cmp] using strict_concrete orders strict p K 1 (by linarith) half one_pos grid

end QuartetPenalty
