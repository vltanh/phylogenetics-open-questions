import Phylogeny

namespace CherryPickingCovers
open Finset

/-- Neighbours in the dependency tree, ignoring the order of an effective
pair once the full sequence has been fixed. -/
def neighbors : List Step → ℕ → Taxa
  | [],_ => ∅
  | (x,y)::s,v => if v=x then insert y (neighbors s v) else if v=y then insert x (neighbors s v) else neighbors s v

theorem neighbor_iff (s : List Step) (v u : ℕ) :
    u∈neighbors s v ↔ (v,u)∈s ∨ (u,v)∈s := by
  induction s with
  | nil => simp [neighbors]
  | cons e s ih =>
    obtain ⟨x,y⟩:=e
    by_cases a:v=x <;> by_cases b:v=y <;> simp [neighbors,a,b,ih,Prod.mk.injEq] <;> aesop

private theorem distinct_ends {H D s} (ok:Valid H D s) {e} (m:e∈s) : e.1≠e.2 := by
  induction ok with
  | stop => simp at m
  | pick ch _ ih => rcases List.mem_cons.mp m with rfl|m;exact ch.2.2.1;exact ih m

theorem neighbors_sub {H D s} (ok:Valid H D s) (v) : neighbors s v ⊆ D.erase v := by
  intro u h
  rcases (neighbor_iff ..).mp h with e|e
  · exact mem_erase.mpr ⟨(distinct_ends ok e).symm,(valid_endpoints ok e).2⟩
  · exact mem_erase.mpr ⟨distinct_ends ok e,(valid_endpoints ok e).1⟩

private theorem no_neighbors {H D s} (ok:Valid H D s) {x} (xm:x∉D) : neighbors s x=∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro i m;rcases (neighbor_iff ..).mp m with e|e
  · exact xm (valid_endpoints ok e).1
  · exact xm (valid_endpoints ok e).2

theorem degree_total {H D s} (ok:Valid H D s) : ∑ i∈D,(neighbors s i).card=2*s.length := by
  induction ok with
  | stop => simp [neighbors]
  | @pick D s x y ch tail ih =>
    rw [←sum_erase_add _ _ ch.1]
    have none:=no_neighbors tail (not_mem_erase x D)
    have each (v) (m:v∈D.erase x) : (neighbors ((x,y)::s) v).card =
        (neighbors s v).card + if v=y then 1 else 0 := by
      have ne: v≠x := (mem_erase.mp m).1
      by_cases vY:v=y
      · have absent : x∉neighbors s v := fun h=>not_mem_erase x D (mem_of_mem_erase (neighbors_sub tail v h))
        subst v;simp [neighbors,Ne.symm ch.2.2.1,absent]
      · simp [neighbors,ne,vY]
    rw [sum_congr rfl each,sum_add_distrib,ih]
    have ym:=mem_erase.mpr ⟨ch.2.2.1.symm,ch.2.1⟩
    simp [neighbors,none,ym];omega

theorem degree_pos {H D s} (ok:Valid H D s) (many:2≤Finset.card D) {v} (vm:v∈D) :
    0<(neighbors s v).card := by
  induction ok with
  | stop h => omega
  | @pick D s x y ch tail ih =>
    by_cases vx:v=x
    · simp [neighbors,vx]
    by_cases vy:v=y
    · simp [neighbors,vx,vy,Ne.symm ch.2.2.1]
    have n := one_lt_card.mpr ⟨v,mem_erase.mpr ⟨vx,vm⟩,y,mem_erase.mpr ⟨ch.2.2.1.symm,ch.2.1⟩,vy⟩
    simpa [neighbors,vx,vy] using ih n (mem_erase.mpr ⟨vx,vm⟩)

private theorem within_positive {s : List Step} {A : Taxa} (p:0<within s A) :
    ∃ e∈s,e.1∈A ∧ e.2∈A := by
  induction s with
  | nil => simp [within] at p
  | cons e s ih =>
    by_cases good:e.1∈A ∧ e.2∈A
    · exact ⟨e,by simp,good⟩
    · have q:within (e::s) A=within s A := by simp [within,List.countP_cons,good]
      obtain ⟨z,zm,inA⟩:=ih (by omega);exact ⟨z,List.mem_cons_of_mem _ zm,inA⟩

theorem connects_pair {H D s} (ok:Valid H D s) {v u : ℕ} (ne:v≠u)
    (positive:0<within s {v,u}) : u∈neighbors s v := by
  obtain ⟨⟨x,y⟩,em,xm,ym⟩:=within_positive positive
  have xy:=distinct_ends ok em
  simp only [mem_insert,mem_singleton,Prod.fst,Prod.snd] at xm ym xy
  apply (neighbor_iff ..).mpr
  rcases xm with rfl|rfl <;> rcases ym with rfl|rfl <;> simp_all

/-- Any connected three-taxon trace has a centre adjacent to its two other taxa. -/
theorem connects_triple {H D s} (ok:Valid H D s) (A : Taxa) (three:A.card=3) (two:within s A=2) :
    ∃ v∈A,A.erase v⊆neighbors s v := by
  induction ok with
  | stop => simp [within] at two
  | @pick D s x y ch tail ih =>
    by_cases both:x∈A ∧ y∈A
    · have cnt : within ((x,y)::s) A=within s A+1 := by simp [within,List.countP_cons,both.1,both.2]
      have erased : within s (A.erase x)=within s A := by
        unfold within;apply List.countP_congr
        intro e em;obtain ⟨l,r⟩:=valid_endpoints tail em
        simp [mem_erase,(mem_erase.mp l).1,(mem_erase.mp r).1]
      have left : (A.erase x).card=2 := by rw [card_erase_of_mem both.1,three]
      obtain ⟨b,c,bc,eq⟩:=card_eq_two.mp left
      have yA:y∈A.erase x:=mem_erase.mpr ⟨ch.2.2.1.symm,both.2⟩
      have some:0<within s {b,c} := by rw [←eq,erased];omega
      have edg:=connects_pair tail bc some
      have e':c∈neighbors s b ↔ b∈neighbors s c := by rw [neighbor_iff,neighbor_iff,or_comm]
      refine ⟨y,both.2,?_⟩
      intro z hz
      by_cases zx:z=x
      · subst z;simp [neighbors,Ne.symm ch.2.2.1]
      have zA:z∈A.erase x:=mem_erase.mpr ⟨zx,(mem_erase.mp hz).2⟩
      have zy: z≠y := (mem_erase.mp hz).1
      rw [eq] at yA zA
      simp only [mem_insert,mem_singleton] at yA zA
      have incl:neighbors s y⊆neighbors ((x,y)::s) y := by simp [neighbors,Ne.symm ch.2.2.1]
      apply incl
      rcases yA with rfl|rfl <;> rcases zA with rfl|rfl <;> tauto
    · have eq:within ((x,y)::s) A=within s A := by simp [within,List.countP_cons,both]
      obtain ⟨v,vm,keep⟩:=ih (eq ▸ two)
      refine ⟨v,vm,keep.trans ?_⟩
      intro u mu;rw [neighbor_iff] at mu ⊢
      exact mu.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

def wedges (s : List Step) (D : Taxa) := D.biUnion fun v=>((neighbors s v).powersetCard 2).image (insert v)

theorem wedge_count (s : List Step) (D : Taxa) :
    (wedges s D).card≤∑ v∈D,(neighbors s v).card.choose 2 :=
  card_biUnion_le.trans (sum_le_sum fun _ _=>(card_image_le).trans (card_powersetCard ..).le)

end CherryPickingCovers
