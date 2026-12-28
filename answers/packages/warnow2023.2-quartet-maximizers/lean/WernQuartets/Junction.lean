module
public import WernQuartets.Compass
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {T : TaxonTree n s} {a b c d : Fin n} {v w : Fin s}

lemma starAt.internal (h : starAt T v a b c d) (ap : Apart a b c d) :
    v ∉ Set.range T.leaf :=
  median_internal ap.1 ap.2.1 ap.2.2.2.1 h.1 h.2.1 h.2.2.2.1

lemma junction_unique (ab : between T v a b) (ac : between T v a c) (bc : between T v b c)
    (ab' : between T w a b) (ac' : between T w a c) (bc' : between T w b c) :
    w = v := by
  rcases onPath.either ab' v with aw|bw
  · rcases onPath.either bc' v with l|r
    · exact onPath.meet ab aw l.symm
    · exact onPath.meet ac aw r
  · rcases onPath.either ac' v with l|r
    · exact onPath.meet ab l bw
    · exact onPath.meet bc bw.symm r

lemma step_to_leaf (a : Fin n) (h : v ∉ Set.range T.leaf) :
    ∃ u, Step T v (T.leaf a) u :=
  get_step T (fun e => h ⟨a,e.symm⟩)

lemma starAt.degree_bound (h : starAt T v a b c d) (ap : Apart a b c d) :
    4 ≤ degree T.graph v := by
  have off := h.internal ap
  obtain ⟨i,hi⟩ := step_to_leaf a off
  obtain ⟨j,hj⟩ := step_to_leaf b off
  obtain ⟨k,hk⟩ := step_to_leaf c off
  obtain ⟨l,hl⟩ := step_to_leaf d off
  have dis : [i,j,k,l].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      not_or,not_false_eq_true,and_true]
    obtain ⟨p,q,r,t,u,x⟩ := h
    have ij := (step_iff hi hj).mp p
    have ik := (step_iff hi hk).mp q
    have il := (step_iff hi hl).mp r
    have jk := (step_iff hj hk).mp t
    have jl := (step_iff hj hl).mp u
    have kl := (step_iff hk hl).mp x
    tauto
  have sub : [i,j,k,l].toFinset ⊆ fan T v := by
    intro z hz
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact fan_mem hi.1
    · exact fan_mem hj.1
    · exact fan_mem hk.1
    · exact fan_mem hl.1
  have eq : [i,j,k,l].toFinset.card = 4 := List.toFinset_card_of_nodup dis
  rw [← fan_card,← eq]
  exact card_le_card sub

lemma coherent_of_iff {α : Type} {P Q : Rule α}
    (h : ∀ {a b c d}, Apart a b c d → (P a b c d ↔ Q a b c d))
    (co : Coherent P) : Coherent Q := by
  constructor
  · intro a b c d ap p
    exact (h (by unfold Apart at *; grind)).mp (co.flip ap ((h ap).mpr p))
  · intro a b c d ap p
    exact (h (by unfold Apart at *; grind)).mp (co.swap ap ((h ap).mpr p))
  · intro a b c d ap p q
    exact co.thin ap ((h ap).mpr p) ((h (by unfold Apart at *; grind)).mpr q)
  · intro a b c d ap
    rcases co.total ap with p|p|p
    · exact .inl ((h ap).mp p)
    · exact .inr (.inl ((h (by unfold Apart at *; grind)).mp p))
    · exact .inr (.inr ((h (by unfold Apart at *; grind)).mp p))
  · intro a b c d x ap xa xb xc xd p
    rcases co.sat ap xa xb xc xd ((h ap).mpr p) with q|q
    · exact .inl ((h (by unfold Apart at *; grind)).mp q)
    · exact .inr ((h (by unfold Apart at *; grind)).mp q)

lemma coherent_binary {Q : Profile n} (mem : Q ∈ binaryProfiles n) :
    Coherent (resolve Q) := by
  obtain ⟨S,h,rfl⟩ := mem
  apply coherent_of_iff (P := disjointPaths S) (fun e => (resolve_profile (disjointPaths S) e).symm)
  constructor
  · exact fun _ p => p.flip
  · exact fun _ p => p.swap
  · exact fun a => display_thin S a
  · intro a b c d ap
    rcases display_or_star S a b c d with p|p|p|⟨u,p⟩
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr p)
    · have lo := p.degree_bound ap
      rw [h u (p.internal ap)] at lo
      omega
  · exact fun _ _ _ _ _ p => display_sat p _

end WernQuartets
