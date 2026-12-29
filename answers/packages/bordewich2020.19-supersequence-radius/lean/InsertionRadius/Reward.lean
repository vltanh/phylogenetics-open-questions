module
public import InsertionRadius.Metric
@[expose] public noncomputable section
namespace InsertionRadius
open Finset

variable {m : ℕ} {V : Finset ℕ} {E : Finset Link} {f : ℕ → ℕ} {e : Link}

def voteText (v : Vote) := rowText (.inl v)
def edgeText (e : Link) := rowText (.inr (.inl e))
def blank (u : ℕ) := rowText (.inr (.inr u))

theorem vote_gain (f : ℕ → ℕ) (v : Vote) (h : v.1.1 < m) :
    edit m m (choiceText f) (voteText v) + (if f v.1.1 = v.1.2 then 1 else 0) = m := by
  obtain ⟨a,ha,eq⟩ := optimal m m (choiceText f) (voteText v)
  let B := exactPairs (choiceText f) (voteText v) a
  have only (p) (hp : p ∈ B) : p = (v.1.1,v.1.1) ∧ f v.1.1 = v.1.2 := by
    have z := (mem_filter.mp hp).2
    simp [choiceText,voteText,rowText] at z
    split at z <;> simp [Prod.ext_iff] at z ⊢
    grind
  have n : B.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    (only _ hp).1.trans (only _ hq).1.symm
  have t : edit m m (choiceText f) (voteText v) + a.card + B.card = m+m := by
    rw [eq];exact accounting ha _ _
  have := ha.size
  split
  next yes =>
    have hh := hit (x:=choiceText f) (y:=voteText v) h (by simp [choiceText,voteText,rowText,yes])
    omega
  next no =>
    have zero : B.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun p hp => no (only _ hp).2)
    have := diagonal m (choiceText f) (voteText v)
    omega

theorem blank_gain (m : ℕ) (f : ℕ → ℕ) (v : ℕ) :
    edit m m (choiceText f) (blank v) = m := by
  obtain ⟨a,h,e⟩ := optimal m m (choiceText f) (blank v)
  have z : exactPairs (choiceText f) (blank v) a = ∅ := by
    ext p; simp [exactPairs,choiceText,blank,rowText]
  have k := accounting h (choiceText f) (blank v)
  rw [z,card_empty,←e] at k
  have := h.size
  have := diagonal m (choiceText f) (blank v)
  omega

def shifted (u : Label) : ℕ × ℕ := (u.1,u.1+1)

theorem edge_match {p : ℕ × ℕ} (h : choiceText f p.1 = edgeText e p.2) :
    (p = shifted e.1 ∧ f e.1.1 = e.1.2) ∨ (p = shifted e.2 ∧ f e.2.1 = e.2.2) := by
  simp [edgeText,rowText,choiceText] at h
  simp only [shifted]
  split_ifs at h <;> simp only [Sum.inl.injEq,Prod.ext_iff] at * <;> grind

theorem edge_gain (f : ℕ → ℕ) (h : pairOK m V e) :
    edit m m (choiceText f) (edgeText e) + (if earns f e then 1 else 0) = m := by
  obtain ⟨a,ha,eq⟩ := optimal m m (choiceText f) (edgeText e)
  obtain ⟨lt,b,_⟩ := h
  let B := exactPairs (choiceText f) (edgeText e) a
  have t : edit m m (choiceText f) (edgeText e) + a.card + B.card = m+m := by
    rw [eq]; exact accounting ha _ _
  have pair (p) (hp : p ∈ B) := edge_match (f:=f) (e:=e) (p:=p) (mem_filter.mp hp).2
  have cap : B.card ≤ 2 := by
    have sub : B ⊆ {shifted e.1,shifted e.2} := by
      intro p hp
      simp only [mem_insert,mem_singleton]
      exact (pair p hp).imp And.left And.left
    exact (card_le_card sub).trans (card_le_two ..)
  have gain : edit m m (choiceText f) (edgeText e) < m → a.card < m := by
    intro good
    have := ha.size
    by_contra! le
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < B.card by omega)
    have straight := ha.straight (by omega) (mem_filter.mp hp).1
    rcases pair _ hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [shifted] at straight
  have diag := diagonal m (choiceText f) (edgeText e)
  split
  next yes =>
    have showBoth : {shifted e.1,shifted e.2} ⊆
        exactPairs (choiceText f) (edgeText e) (along 1 (m-1)) := by
      intro p hp
      rcases mem_insert.mp hp with rfl|s
      · refine mem_filter.mpr ⟨along_mem (by omega),?_⟩
        simp [shifted,choiceText,edgeText,rowText,yes.1]
      obtain rfl := mem_singleton.mp s
      refine mem_filter.mpr ⟨along_mem (by omega),?_⟩
      simp [shifted,choiceText,edgeText,rowText,yes.2,Ne.symm lt.ne]
    have ne : shifted e.1 ≠ shifted e.2 := by simp [shifted,lt.ne]
    have w := card_le_card showBoth
    rw [card_pair ne] at w
    have hm := along_ok 1 (m-1) (m:=m) (by omega)
    have := edit_le hm (choiceText f) (edgeText e)
    have := accounting hm (choiceText f) (edgeText e)
    have := along_card 1 (m-1)
    omega
  next no =>
    have one : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      have := pair p hp
      have := pair q hq
      unfold earns at no
      grind
    omega

def reward (f : ℕ → ℕ) : Row → ℕ
  | .inl (p,_) => if f p.1 = p.2 then 1 else 0
  | .inr (.inl e) => if earns f e then 1 else 0
  | .inr (.inr _) => 0

theorem row_reward (hf : assignment m V f) (E : Finset Link) (b n : ℕ) :
    (∑ r ∈ corpus m V E b n, reward f r) = m*b + earned E f := by
  have row (i) (hi : i ∈ range m) : (∑ v ∈ V, ∑ j ∈ range b, reward f (.inl ((i,v),j))) = b := by
    simp [reward,hf _ (mem_range.mp hi)]
  rw [corpus,sum_disjSum,sum_disjSum,votes,sum_product,sum_product,sum_congr rfl row]
  simp [reward,earned]

theorem exact_price (h : ∀ e ∈ E, pairOK m V e) (hf : assignment m V f) (b n : ℕ) :
    priced m m (choiceText f) (corpus m V E b n) + (m*b + earned E f) =
      (corpus m V E b n).card*m := by
  rw [priced,←row_reward hf E b n,←sum_add_distrib]
  apply sum_const_nat
  intro r hr
  rw [corpus,mem_disjSum] at hr
  rcases hr with ⟨v,hv,rfl⟩|⟨u,hu,rfl⟩
  · exact vote_gain f v (mem_range.mp (mem_product.mp (mem_product.mp hv).1).1)
  rcases mem_disjSum.mp hu with ⟨e,he,rfl⟩|⟨i,_,rfl⟩
  · exact edge_gain f (h e he)
  exact blank_gain _ _ _

end InsertionRadius
