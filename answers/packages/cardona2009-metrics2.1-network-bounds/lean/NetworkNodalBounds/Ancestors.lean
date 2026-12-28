module

public import NetworkNodalBounds.Credit

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Plan
variable {n : ℕ} (p : Plan n) {x y z : p.Port} {i j : Fin n}

def above (i : Fin n) :=
  univ.filter (fun j => ∃ x, p.line x = j ∧ p.net.Reaches x (p.tip i))

theorem member (h : p.net.Reaches x (p.tip i)) : p.line x ∈ p.above i :=
  mem_filter.mpr ⟨mem_univ _,_,rfl,h⟩

theorem self (i) : i ∈ p.above i :=
  p.member (x:=p.tip i) (reaches_self _)

theorem along_path (he : p.line x = p.line y) (ht : p.tick x ≤ p.tick y) :
    p.net.Reaches x y ∧ p.net.dominates x y := by
  induction y using WellFounded.induction (measure p.tick).wf with
  | h y ih =>
    by_cases eq : x = y
    · rw [eq];exact ⟨reaches_self _,dominates_self _⟩
    have hl : p.tick x < p.tick y := lt_of_le_of_ne ht (fun h => eq (p.eq he h))
    have hn : ¬ p.start y := fun h => hl.not_ge (h x he)
    obtain ⟨z,hz⟩ := p.in_line hn
    have hz' : p.tick x ≤ p.tick z := le_of_not_gt fun l =>
      hl.not_ge (hz.2.2 _ (he.trans hz.1.symm) l)
    obtain ⟨r,d⟩ := ih z hz.2.1 (he.trans hz.1.symm) hz'
    have a := (p.edge _ _).mpr (Or.inl hz)
    refine ⟨reaches_trans r (edge_reaches a),dominates_step (no_root p.decoded a) ?_⟩
    exact fun _ g => unique_in (p.along_tree hz) a g ▸ d

theorem above_closed (i) : p.closed (p.above i) := by
  intro x y h hy
  obtain ⟨z,hz,hr⟩ := (mem_filter.mp hy).2
  obtain ⟨v,hv,hc⟩ := p.cross_exists (p.start_head y)
    (show p.val.feed x (p.line (p.head y)) = true from by rw [p.line_head];exact h)
  have he := (p.line_head y).trans hz.symm
  have hline := (p.along_path he (p.start_head _ _ he.symm)).1
  exact mem_filter.mpr ⟨mem_univ _,v,hv,reaches_trans (edge_reaches
    ((p.edge _ _).mpr (Or.inr hc))) (reaches_trans hline hr)⟩

theorem witness (hj : j ∈ p.above i) (hne : i ≠ j) :
    ∃ x, p.line x = j ∧ p.net.IsTreeVertex x ∧ p.net.IsCommonSemistrict i j x := by
  have aux (x) (he : p.line x = j) (h : p.net.Reaches x (p.tip i)) :
      p.net.IsCommonSemistrict i j x := by
    have ht := p.along_path (x:=x) (y:=p.tip j) he (p.tip_le x)
    exact ⟨h,ht.1,Or.inr ht⟩
  obtain ⟨x,hx,hr⟩ := (mem_filter.mp hj).2
  by_cases hd : p.net.IsTreeVertex x
  · exact ⟨x,hx,hd,aux _ hx hr⟩
  obtain ⟨r,hp⟩ := hr
  rcases first_edge hp with hh|⟨y,hy,hr⟩
  · exact (hne ((congrArg p.line hh.1).symm.trans hx)).elim
  have hh := p.has_child ((p.edge _ _).mp hy)
  obtain ⟨v,hv⟩ := p.out_line hh
  have eq := unique_out (p.hybrid_out hd).1 ((p.edge _ _).mpr (Or.inl hv)) hy
  have he := (congrArg p.line eq.symm).trans (hv.1.symm.trans hx)
  exact ⟨y,he,(p.hybrid_out hd).2 _ hy,aux _ he hr⟩

theorem deficit (hl : p.net.IsLCSA i j x) (hj : j ∈ p.above i) (hne : i ≠ j) :
    2 * p.rank (p.above i) j ≤ p.credit (p.above i) x := by
  obtain ⟨y,hy,ht,hc⟩ := p.witness hj hne
  obtain ⟨r,hr⟩ := hl.2 _ hc
  have h₁ := (p.credit_path hr (p.above_closed i) (p.member hl.1.1)).2
  have h₂ := p.rank_time (p.above i) ht
  have := length_pos hr
  rw [credit,hy] at h₁
  rw [hy] at h₂
  omega

def cost (p : Plan n) (i j : Fin n) :=
  if j ∈ p.above i then 2*p.rank (p.above i) j - 1 else 0

def extra (p : Plan n) (i : Fin n) := p.rank (p.above i) i - 1

theorem extra_le (i : Fin n) : p.extra i ≤ p.rank univ i - 1 :=
  Nat.sub_le_sub_right (p.rank_sub _) _

theorem charge (hn : 2 ≤ n) (hne : i ≠ j) :
    p.net.split i j - 1 + p.cost i j ≤ (n - 2) + p.extra i := by
  obtain ⟨x,r,hl,hp,he⟩ := split_entry p.decoded.valid i j
  have hh := (p.credit_path hp (p.above_closed i) (p.self i)).2
  change _ ≤ p.credit _ (p.tip i) + 1 at hh
  rw [p.credit_tip] at hh
  have := p.credit_pos (p.above i) x
  have := split_pos p.decoded hne
  unfold cost extra
  split
  · rename_i hj
    have := p.deficit hl hj hne
    omega
  omega

end Plan

end NetworkNodalBoundsChallenge
