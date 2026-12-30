module

public import CassThreeTrees.Lowest
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace CassThreeTrees

section

open Finset

variable {G : Digraph} {S : Finset Nat} {r : Nat} {L : Taxon → Nat}

theorem count_extra (hs : Represents G S r L) {b x y : Nat}
    (hb : b ∈ retics G S r) (hx : x ∈ retics G S r) (hy : y ∈ retics G S r)
    (nbx : x ≠ b) (nby : y ≠ b)
    (triple : x = y → 2 < (incoming G S x).card) :
    S.card - 1 + 3 ≤ ∑ v ∈ S, (incoming G S v).card := by
  obtain ⟨f,hf⟩ := hs.switch
  obtain ⟨bm,bd⟩ := mem_filter.mp hb
  obtain ⟨xm,xd⟩ := mem_filter.mp hx
  obtain ⟨ym,yd⟩ := mem_filter.mp hy
  have count : (∑ v ∈ S.erase r, (1 + (if v = b then 1 else 0) +
        (if v = x then 1 else 0) + (if v = y then 1 else 0))) ≤
      ∑ v ∈ S, (incoming G S v).card := by
    apply le_trans _ (Finset.sum_le_sum_of_subset (erase_subset r S))
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    have pos := card_pos.mpr ⟨_,hf.choose v hv hne⟩
    by_cases ev : v = b
    · subst v
      simp [nbx.symm,nby.symm]
      exact bd
    by_cases ex : v = x
    · subst v
      by_cases e : x = y
      · have h := triple e
        subst y
        simp [nbx]
        omega
      · simp [ev,e]
        omega
    by_cases ey : v = y
    · subst v
      simp [ev,ex]
      omega
    · simp [ev,ex,ey]
      exact card_pos.mp pos
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_ite_eq',bm,xm,ym,
    ↓reduceIte, card_erase_of_mem hs.root] at count
  omega

theorem at_least_three (hs : Represents G S r L) :
    S.card - 1 + 3 ≤ ∑ v ∈ S, (incoming G S v).card := by
  let b := (retics G S r).max' hs.has_retic
  have hb : b ∈ retics G S r := max'_mem _ _
  obtain ⟨f,g,h,hf,hg,hh,⟨v,hv,nr,nb,ne⟩,fh,gh⟩ :=
    distinct_switchings hs (mem_erase.mp (mem_filter.mp hb).1).2
      (fun v hv => show v ≤ b from le_max' _ _ hv)
  have hv' := hf.different hg hv nr ne
  by_cases vf : f v = h v
  · obtain ⟨w,hw,nr',nb',df⟩ := fh
    exact count_extra hs hb hv' (hf.different hh hw nr' df) nb nb'
      (fun e => False.elim (df (e ▸ vf)))
  by_cases vg : g v = h v
  · obtain ⟨w,hw,nr',nb',df⟩ := gh
    exact count_extra hs hb hv' (hg.different hh hw nr' df) nb nb'
      (fun e => False.elim (df (e ▸ vg)))
  exact count_extra hs hb hv' hv' nb nb fun _ => two_lt_card.mpr
    ⟨_,hf.choose v hv nr,_,hg.choose v hv nr,_,hh.choose v hv nr,ne,vf,vg⟩

theorem level_lower_bound (G : Digraph) (S : Finset Nat) (r : Nat) (L : Taxon → Nat)
    (k : Nat) (hs : Represents G S r L) (level : LevelAtMost G S k) : 3 ≤ k := by
  obtain ⟨T,sub,t,M,h,block⟩ := representing_block hs
  have h1 := at_least_three h
  have h2 := level T sub t h.root block
  omega

end

end CassThreeTrees
