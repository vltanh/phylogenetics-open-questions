module

public import NetworkNodalBounds.Ranks
public import NetworkNodalBounds.Encode

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Plan
variable {n : ℕ} (p : Plan n) {x y z : p.Port} {i j : Fin n}

def closed (s : Finset (Fin n)) := ∀ i j, p.val.feed i j = true → j ∈ s → i ∈ s

theorem higher (h : p.net.arc x y = true) (s : Finset (Fin n)) (hs : p.closed s)
    (hy : p.line y ∈ s) :
    p.line x ∈ s ∧ p.credit s x < p.credit s y := by
  have he := (p.edge _ _).mp h
  have ht := p.temporal h
  unfold credit
  rcases he with a|a
  · rw [a.1]
    exact ⟨hy,Nat.add_lt_add_right (p.passed_lt (Or.inl a) a.2.1) _⟩
  have hx := hs _ _ a.1 hy
  have hr := p.rank_lt hx (Or.inl (p.property.2.1 _ _ a.1))
  refine ⟨hx,?_⟩
  by_cases d : p.net.IsTreeVertex y
  · have := p.passed_lt (Or.inr a) (ht.1 d)
    omega
  have eq : p.passed x = p.passed y := by unfold passed;rw [ht.2 d]
  obtain ⟨_,i,j,hi,hj,hne⟩ := (p.merge_iff _).mp ((p.nontree_iff _).mp d)
  have h₁ := p.rank_lt (hs _ _ hi hy) (Or.inl (p.property.2.1 _ _ hi))
  have h₂ := p.rank_lt (hs _ _ hj hy) (Or.inl (p.property.2.1 _ _ hj))
  have h₃ : p.rank s i ≠ p.rank s j := fun e =>
    hne (p.rank_inj _ (hs _ _ hi hy) (hs _ _ hj hy) e)
  rw [eq]
  omega

theorem credit_path {r : List p.Port} (h : p.net.IsPath x y r)
    {s : Finset (Fin n)} (hs : p.closed s) (hy : p.line y ∈ s) :
    p.line x ∈ s ∧ p.credit s x + r.length ≤ p.credit s y + 1 := by
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp h.2.1
  induction t using List.reverseRecOn generalizing y with
  | nil =>
    have he : y = x := Option.some.inj h.1
    subst y
    exact ⟨hy,by simp⟩
  | append_singleton t z ih =>
    have c := List.isChain_append.mp h.chain
    have a := c.2.2 z (by simp) y rfl
    obtain ⟨hz,hl⟩ := p.higher a s hs hy
    obtain ⟨hx,hk⟩ := ih (y:=z) hz ⟨by simpa using h.1,by simp,(chain_iff _).mp c.1⟩
    refine ⟨hx,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem depth_cap (i : Fin n) : p.net.depth i ≤ n-1 + (p.rank univ i - 1) := by
  have hi := depth_le p.decoded.valid i (p.credit univ)
    (fun _ _ h => (p.higher h univ (fun _ _ _ _ => mem_univ _) (mem_univ _)).2)
  change _ ≤ p.credit univ (p.tip i) at hi
  rw [p.credit_tip] at hi
  have := p.credit_pos univ p.net.root
  omega

end Plan

end NetworkNodalBoundsChallenge
