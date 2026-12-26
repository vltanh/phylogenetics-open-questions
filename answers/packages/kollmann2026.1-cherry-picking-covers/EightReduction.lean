import EightStar
import MinimumCover

namespace CherryPickingCovers
open Finset

namespace EightReduction
abbrev Edges := Finset Taxa

def edges : List Step → Edges
  | [] => ∅
  | (x,y)::s => insert {x,y} (edges s)

def induced (E : Edges) (A : Taxa) := E.filter (·⊆A)

def ForestOn (D : Taxa) (E : Edges) :=
  (∀ e∈E,e⊆D ∧ e.card=2) ∧ ∀ A⊆D,A.Nonempty → (induced E A).card+1≤A.card

def TreeOn (D : Taxa) (E : Edges) := ForestOn D E ∧ E.card+1=D.card

def spanned (G : Fin 5 → Edges) (D : Taxa) :=
  ∀ A∈demands D,∃ i,(induced (G i) A).card+1=A.card

theorem edge_valid {H D s} (v:Valid H D s) : ∀ e∈edges s,e⊆D ∧ e.card=2 := by
  induction v with
  | stop => simp [edges]
  | @pick D t x y ch _ ih =>
    intro e em
    rcases mem_insert.mp em with rfl|tail
    · exact ⟨insert_subset ch.1 (singleton_subset_iff.mpr ch.2.1),by simp [ch.2.2.1]⟩
    · obtain ⟨ss,ct⟩:=ih _ tail
      exact ⟨ss.trans (erase_subset ..),ct⟩

theorem induced_within {H D s} (v:Valid H D s) (A:Taxa) :
    (induced (edges s) A).card=within s A := by
  induction v with
  | stop => simp [induced,edges,within]
  | @pick D t x y ch tail ih =>
    have fresh : ({x,y}:Taxa) ∉edges t := by
      intro m
      have bad := (edge_valid tail _ m).1 (show x∈({x,y}:Taxa) by simp)
      exact (mem_erase.mp bad).1 rfl
    have rest : ({x,y}:Taxa) ∉induced (edges t) A := fun m=>fresh (mem_filter.mp m).1
    by_cases both:x∈A ∧ y∈A
    · obtain ⟨xm,ym⟩:=both
      simp [edges,induced,filter_insert,insert_subset_iff,xm,ym,fresh,within,List.countP_cons,
        show ∀ e∈(edges t).filter (·⊆A), e≠({x,y}:Taxa) from fun e m eq=>rest (eq ▸ m),card_insert_of_not_mem rest,
        ←ih]
      simpa [induced,within] using ih
    · have no:¬({x,y}:Taxa)⊆A := fun h=>both ⟨h (by simp),h (by simp)⟩
      simp [edges,induced,filter_insert,no,within,List.countP_cons,both] at ih ⊢
      exact ih

theorem sequence_tree {H D s} (v:Valid H D s) : TreeOn D (edges s) := by
  have included: induced (edges s) D=edges s := filter_true_of_mem (fun e m=>(edge_valid v e m).1)
  have all:within s D=s.length := by
    unfold within
    apply List.countP_eq_length.mpr
    intro e em;simpa using valid_endpoints v em
  refine ⟨⟨edge_valid v,fun A _ ne=>?_⟩,?_⟩
  · rw [induced_within v];exact within_forest v A ne
  · rw [←included,induced_within v,all];exact valid_length v

def bounded (G : Fin 5 → Edges) (D : Taxa) :=
  ∀ i,∀ v∈D,((G i).filter (v∈·)).card≤4

/-- The small-degree exhaustive result, expressed using exactly the pair and triple rows. -/
def LowDegreeObstruction := ∀ G : Fin 5 → Edges, (∀ i,TreeOn (range 8) (G i)) →
  bounded G (range 8) → ¬(∀ A∈demands (range 8),A.card≤3 → ∃ i,(induced (G i) A).card+1=A.card)

/-- Each seven-label forest in the four unrestricted positions can be extended
to a tree without losing any already tight row. Only the special two-edge
forest must keep its size. The two complete enumeration implementations use
this elementary forest extension and relabel the seven-element vertex set. -/
def SevenObstruction := ∀ D⊆range 8,D.card=7 → ∀ G : Fin 5 → Edges,
  (∀ i,ForestOn D (G i)) → (∃ i,(G i).card≤2) → ¬spanned G D

theorem induced_forest {D E} (F:ForestOn D E) {U:Taxa} (u:U⊆D) : ForestOn U (induced E U) := by
  constructor
  · intro e em;obtain ⟨orig,ss⟩:=mem_filter.mp em;exact ⟨ss,(F.1 _ orig).2⟩
  · intro A sub ne
    have eq:induced (induced E U) A=induced E A := by
      ext e;simp only [induced,mem_filter];exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans sub⟩,h.2⟩⟩
    rw [eq];exact F.2 _ (sub.trans u) ne

theorem five_obstruction (seven:SevenObstruction) (low:LowDegreeObstruction) :
    ¬∃ G : Fin 5→Edges, (∀ i,TreeOn (range 8) (G i)) ∧ spanned G (range 8) := by
  rintro ⟨G,tree,covers⟩
  by_cases small:bounded G (range 8)
  · exact low G tree small (fun A am _=>covers A am)
  unfold bounded at small;push_neg at small
  obtain ⟨i,v,vm,deg⟩:=small
  let U:=(range 8).erase v
  have us:U⊆range 8:=erase_subset ..
  have size:U.card=7:=by simp [U,card_erase_of_mem vm]
  let F:=fun j=>induced (G j) U
  apply seven U us size F (fun j=>induced_forest (tree j).1 us)
  · refine ⟨i,?_⟩
    have split := filter_card_add_filter_neg_card_eq_card (s:=G i) (fun e=>v∈e)
    have eq:(G i).filter (fun e=>v∉e)=F i := by
      ext e;simp only [F,induced,mem_filter];apply and_congr_right;intro em
      have sub:=((tree i).1.1 e em).1
      constructor
      · intro nv x xm;exact mem_erase.mpr ⟨fun eq=>nv (eq ▸ xm),sub xm⟩
      · intro t vm';exact (mem_erase.mp (t vm')).1 rfl
    rw [eq] at split
    have sz:=(tree i).2;simp only [card_range] at sz;omega
  · intro A am
    obtain ⟨sub,big⟩:=mem_filter.mp am
    have au:=mem_powerset.mp sub
    obtain ⟨j,ct⟩:=covers A (mem_filter.mpr ⟨mem_powerset.mpr (au.trans us),big⟩)
    refine ⟨j,?_⟩
    have eq:induced (F j) A=induced (G j) A := by
      ext e;simp only [F,induced,mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans au⟩,h.2⟩⟩
    rwa [eq]

/-- Formal interface from the two finite graph obstructions to the ordinary
operational covering problem. Any five-sequence budget may repeat entries. -/
theorem star_eight_lower (seven:SevenObstruction) (low:LowDegreeObstruction) :
    ¬Cover ∅ (range 8) (demands (range 8)) 5 := by
  rintro ⟨S,len,valid,all⟩
  have dem : ({0,1}:Taxa)∈demands (range 8) := by decide
  obtain ⟨fallback,fm,_⟩:=all _ dem
  let seq (i:Fin 5) := if h:i.val<S.length then S.get ⟨i.val,h⟩ else fallback
  have ok (i) : Valid ∅ (range 8) (seq i) := by
    dsimp [seq];split_ifs <;> exact valid _ (by first | exact List.get_mem .. | exact fm)
  apply five_obstruction seven low
  refine ⟨fun i=>edges (seq i),fun i=>sequence_tree (ok i),?_⟩
  intro A am
  obtain ⟨s,sm,one⟩:=all A am
  obtain ⟨j,eq⟩:=List.mem_iff_get.mp sm
  let i:Fin 5:=⟨j.val,lt_of_lt_of_le j.isLt len⟩
  have at_i : seq i=s := by simp [seq,i,j.isLt];exact eq
  have sub:=mem_powerset.mp (mem_filter.mp am).1
  have pos:A.Nonempty := card_pos.mp (by have:= (mem_filter.mp am).2;omega)
  rw [inter_eq_left.mpr sub] at one
  have run_pos:=card_pos.mpr (run_nonempty ∅ s pos)
  have ct:=(reduces_iff (valid _ sm) A pos sub).mp (by omega)
  refine ⟨i,?_⟩;rw [induced_within (ok i),at_i];exact ct

/-- The unconditional interval established in the kernel, before using the
two external finite obstructions. -/
theorem star_eight_sandwich :
    5 ≤ minimumCover ∅ (range 8) (demands (range 8)) ∧
    minimumCover ∅ (range 8) (demands (range 8)) ≤ 6 := by
  have feasible:=minimum_cover_spec ∅ (range 8) (by simp [Laminar]) (by decide) (demands (range 8))
  refine ⟨?_,feasible.2 star_eight_upper⟩
  by_contra! small
  obtain ⟨S,len,valid,all⟩:=feasible.1
  have cap:S.length≤4:=by omega
  have q:=complete_quadratic (complete_of_list S valid all) (by decide)
    (show S.length≤(range 8).card-1 by simp;omega)
  have exclude (k:ℕ) (bound:k≤4) : ¬((8:ℚ)*(8-1)≤3*((k:ℚ)*(8-k)+(2*k-8)*(8-1))) := by
    interval_cases k <;> norm_num
  apply exclude S.length cap
  simpa only [card_range] using q

theorem star_eight_exact (seven:SevenObstruction) (low:LowDegreeObstruction) :
    minimumCover ∅ (range 8) (demands (range 8))=6 := by
  have feasible:=minimum_cover_spec ∅ (range 8) (by simp [Laminar]) (by decide) (demands (range 8))
  have ub:=feasible.2 star_eight_upper
  have lb : ¬minimumCover ∅ (range 8) (demands (range 8))≤5 := by
    intro sm
    obtain ⟨S,len,valid,all⟩:=feasible.1
    exact star_eight_lower seven low ⟨S,len.trans sm,valid,all⟩
  omega

end EightReduction
end CherryPickingCovers
