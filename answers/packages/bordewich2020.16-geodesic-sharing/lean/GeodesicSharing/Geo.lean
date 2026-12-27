module
public import GeodesicSharing.Trace
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z u v : V} {e : Edge} {G S T : Network} {a b : ℝ≥0}

theorem WalkLen.bound (p : WalkLen G x y a) : distIn G x y ≤ ↑a :=
  sInf_le ⟨a,rfl,p⟩

theorem le_dist_iff : ↑a ≤ distIn G x y ↔ ∀ r, WalkLen G x y r → a ≤ r := by
  constructor
  · exact fun h _ p => ENNReal.coe_le_coe.mp (h.trans p.bound)
  intro h
  apply le_sInf
  rintro _ ⟨r,rfl,p⟩
  exact ENNReal.coe_le_coe.mpr (h r p)

theorem trace_of_dist (h : distIn G x y = ↑a) :
    ∃ S ⊆ G, Trace x y S ∧ mass S = a := by
  let U := G.powerset.filter (Trace x y)
  have hu : U.Nonempty := by
    by_contra n
    have inf : ⊤ ≤ distIn G x y := by
      apply le_sInf
      rintro _ ⟨_,rfl,p⟩
      obtain ⟨S,s,t,_⟩ := p.trace
      exact (n ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,t⟩⟩).elim
    rw [h] at inf
    exact (ENNReal.coe_ne_top : (a : ℝ≥0∞) ≠ ⊤) (top_unique inf)
  obtain ⟨S,m,k⟩ := exists_min_image U mass hu
  obtain ⟨s,t⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  refine ⟨S,sub,t,le_antisymm ?_ (le_dist_iff.mp h.ge _ (t.walk sub))⟩
  apply ENNReal.coe_le_coe.mp
  rw [← h,le_dist_iff]
  intro r p
  obtain ⟨T,i,j,l⟩ := p.trace
  exact (k _ (mem_filter.mpr ⟨mem_powerset.mpr i,j⟩)).trans l

def score (f : Edge → ℕ) (S : Network) := ∑ e ∈ S, f e

theorem score_mono {f : Edge → ℕ} (s : S ⊆ T) : score f S ≤ score f T :=
  sum_le_sum_of_subset_of_nonneg s fun _ _ _ => Nat.zero_le _

def Separates (f : Edge → ℕ) (G : Network) :=
  ∀ ⦃S T⦄, S ⊆ G → T ⊆ G → score f S = score f T → S = T

theorem separate (G : Network) : ∃ f, Separates f G := by
  induction G using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ _ i j _ => (subset_empty.mp i).trans (subset_empty.mp j).symm⟩
  | @insert e G n ih =>
    obtain ⟨f,h⟩ := ih
    let g := fun i => if i = e then score f G + 1 else f i
    have val (S : Network) (s : S ⊆ insert e G) :
        S.erase e ⊆ G ∧ score g S = score f (S.erase e) +
          if e ∈ S then score f G + 1 else 0 := by
      have a : S.erase e ⊆ G := by
        intro i m
        obtain ⟨k,l⟩ := mem_erase.mp m
        exact (mem_insert.mp (s l)).resolve_left k
      have t : score g (S.erase e) = score f (S.erase e) :=
        sum_congr rfl fun _ m => ite_eq_right (mem_erase.mp m).1
      refine ⟨a,?_⟩
      rw [← t]
      split
      next m => simpa only [score, show g e = score f G + 1 from ite_eq_left rfl] using
        (sum_erase_add S g m).symm
      next m => rw [erase_eq_of_notMem m,add_zero]
    refine ⟨g,?_⟩
    intro S T s t eq
    obtain ⟨is,es⟩ := val S s
    obtain ⟨it,et⟩ := val T t
    rw [es,et] at eq
    have as := score_mono (f := f) is
    have at' := score_mono (f := f) it
    have iff : e ∈ S ↔ e ∈ T := by split_ifs at eq <;> first | tauto | omega
    have er := h is it (by simp only [iff,add_left_inj] at eq;exact eq)
    ext i
    by_cases k : i = e
    · rwa [k]
    simpa [k] using (show i ∈ S.erase e ↔ i ∈ T.erase e from by rw [er])

structure Good (G : Network) (f : Edge → ℕ) (x y : V) (S : Network) : Prop where
  sub : S ⊆ G
  tr : Trace x y S
  best : ∀ ⦃T⦄, T ⊆ G → Trace x y T → mass S ≤ mass T ∧
    (mass S = mass T → score f S ≤ score f T)

variable {f : Edge → ℕ}

theorem Good.choose (f : Edge → ℕ) (h : distIn G x y = ↑a) :
    ∃ S, Good G f x y S ∧ mass S = a := by
  obtain ⟨S,s,t,r⟩ := trace_of_dist h
  let U := G.powerset.filter fun T => Trace x y T ∧ mass T = a
  obtain ⟨T,m,k⟩ := exists_min_image U (score f)
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,t,r⟩⟩
  obtain ⟨p,q,w⟩ := mem_filter.mp m
  refine ⟨T,⟨mem_powerset.mp p,q,?_⟩,w⟩
  intro L i j
  rw [w]
  exact ⟨le_dist_iff.mp h.ge _ (j.walk i),fun eq =>
    k _ (mem_filter.mpr ⟨mem_powerset.mpr i,j,eq.symm⟩)⟩

theorem Good.rev (p : Good G f x y S) : Good G f y x S :=
  ⟨p.sub,p.tr.rev,fun _ i j => p.best i j.rev⟩

theorem Good.bound (p : Good G f x y S) (q : WalkLen G x y a) : mass S ≤ a := by
  obtain ⟨T,s,t,l⟩ := q.trace
  exact (p.best s t).1.trans l

theorem Good.walk (p : Good G f x y S) : WalkLen G x y (mass S) := p.tr.walk p.sub

theorem Good.unique (sep : Separates f G) (p : Good G f x y S) (q : Good G f x y T) :
    S = T := by
  have l := p.best q.sub q.tr
  have r := q.best p.sub p.tr
  have eq := le_antisymm l.1 r.1
  exact sep p.sub q.sub (le_antisymm (l.2 eq) (r.2 eq.symm))

theorem Good.left (p : Good G f x y (S ∪ T)) (l : Trace x z S)
    (r : Trace z y T) (d : Disjoint S T) : Good G f x z S := by
  refine ⟨subset_union_left.trans p.sub,l,?_⟩
  intro U i j
  obtain ⟨R,s,t,b⟩ := ((j.walk (subset_union_left (s₂ := T))).add
    (r.walk subset_union_right)).trace
  have m := p.best (s.trans (union_subset i (subset_union_right.trans p.sub))) t
  have le := m.1.trans b
  rw [mass_union d] at le
  refine ⟨le_of_add_le_add_right le,fun eq => ?_⟩
  have a := m.2 (le_antisymm m.1 (by rw [mass_union d,eq]; exact b))
  have u : score f (U ∪ T) + score f (U ∩ T) = score f U + score f T := sum_union_inter ..
  have cmp : score f (S ∪ T) ≤ score f U + score f T :=
    (a.trans (score_mono s)).trans (u ▸ self_le_add_right ..)
  rw [show score f (S ∪ T) = score f S + score f T from sum_union d] at cmp
  exact le_of_add_le_add_right cmp

def nodes (x y : V) (S : Network) := insert x (insert y (vertices S))

theorem Good.split (p : Good G f x y S) (m : z ∈ nodes x y S) :
    ∃ L R : Network, Good G f x z L ∧ Good G f z y R ∧ Disjoint L R ∧ S = L ∪ R := by
  have a : ∃ L R : Network, Trace x z L ∧ Trace z y R ∧ Disjoint L R ∧ S = L ∪ R := by
    simp only [nodes,mem_insert] at m
    rcases m with rfl|rfl|h
    · exact ⟨∅,_,.nil _,p.tr,disjoint_empty_left ..,(empty_union _).symm⟩
    · exact ⟨_,∅,p.tr,.nil _,disjoint_empty_right ..,(union_empty _).symm⟩
    exact p.tr.split h
  obtain ⟨L,R,l,r,d,rfl⟩ := a
  have k := p.rev
  rw [union_comm] at k
  exact ⟨L,R,p.left l r d,(k.left r.rev l.rev d.symm).rev,d,rfl⟩

end GeodesicSharing
