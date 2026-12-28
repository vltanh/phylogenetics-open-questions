module
public import CladeTriplets.Comb
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

variable {d x y l : Fin n}

theorem cover_pair (T : Tree n) (c d : Fin n) :
    let P := cover T {c,d}
    P ∈ T.nodes ∧ c ∈ P ∧ d ∈ P ∧
    ∀ V ∈ T.nodes, c ∈ V → d ∈ V → P ⊆ V := by
  have i : ({c,d} : Clade n).Nonempty := by simp
  exact ⟨cover_node T i,sub_cover T i (by simp),sub_cover T i (by simp),
    fun V v u w => (cover_le i v).mpr (insert_subset u (singleton_subset_iff.mpr w))⟩

theorem leftEnd_spec (T : Tree n) (fine : Bool) (cd : c < d) :
    let L := leftEnd T fine c d
    L ∈ T.nodes ∧ c ∈ L ∧ (∀ x, x ∈ L ↔ linked T fine x c d) := by
  obtain ⟨v,u,w,h⟩ := cover_pair T c d
  cases fine
  · refine ⟨v,u,fun x => ?_⟩
    simp only [leftEnd,linked,Bool.false_eq_true,ite_false]
    exact ⟨fun e ⟨A,a,b,f,g⟩ => g (h A a b f e),fun e => by
      by_contra z
      exact e ⟨_,v,u,w,z⟩⟩
  have k : 1 < (cover T {c,d}).card := one_lt_card.mpr ⟨c,u,d,w,cd.ne⟩
  obtain ⟨H,j,t⟩ := child_of v u k
  obtain ⟨g,p,r⟩ := child_info j
  have f : d ∉ H := fun e => (ssubset_def.mp p).2 (h H g t e)
  have e : leftEnd T true c d = H := by
    ext x
    simp only [leftEnd,ite_true,mem_biUnion,mem_filter,id_eq]
    constructor
    · rintro ⟨V,⟨a,b⟩,l⟩
      exact child_unique a j b t ▸ l
    exact fun l => ⟨H,⟨j,t⟩,l⟩
  dsimp only
  rw [e]
  refine ⟨g,t,fun x => ?_⟩
  simp only [linked,ite_true]
  refine ⟨fun i => ⟨H,g,i,t,f⟩,?_⟩
  rintro ⟨V,a,b,m,o⟩
  rcases T.chain a g m t with s|s
  · exact s b
  by_cases i : H = V
  · exact i.symm ▸ b
  have q := parent_le (T.inhabited_nodes _ g) a (Finset.ssubset_iff_subset_ne.mpr ⟨s,i⟩)
  rw [r] at q
  exact (o (q w)).elim

theorem endpoint (T : Tree n) (i : intervals T) (fine : Bool) (cd : c < d)
    (l : Fin n) (h : IsLeast (↑(leftEnd T fine c d) : Set (Fin n)) l) :
    l ≤ c ∧ ∀ x ≤ c, (linked T fine x c d ↔ l ≤ x) := by
  obtain ⟨g,t,k⟩ := leftEnd_spec T fine cd
  exact ⟨h.2 t,fun x u => (k x).symm.trans
    ⟨fun m => h.2 m,fun m => i _ g _ _ _ h.1 t m u⟩⟩

end CladeTriplets
