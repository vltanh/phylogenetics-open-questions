module
public import RMNetwork.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

theorem retic_limit {n r : ℕ} (N : Network n r) (hN : N.Valid) :
    r + 2 ≤ n := by
  obtain ⟨hroot,hout,_,_,retic,rest,child,noHybrid⟩ := hN
  let leaves := univ.image (fun i => N.leaf i)
  let ret := univ.image (fun i => N.retic i)
  have countL : leaves.card = n :=
    (card_image_of_injective _ N.leaf.injective).trans (by simp)
  have countR : ret.card = r :=
    (card_image_of_injective _ N.retic.injective).trans (by simp)
  have noRoot : N.root ∉ ret := by
    simp only [ret,mem_image,mem_univ,true_and,not_exists]
    intro i hi
    have a := (retic i).1
    rw [hi,hroot] at a
    contradiction
  have exists_child : ∀ v : Vertex n r, v ∈ leavesᶜ →
      ∃ u, N.arc v u ∧ N.indegree u = 1 := by
    intro v hv
    apply child
    by_cases e : v = N.root
    · rw [e,hout]; decide
    by_cases f : ∃ i, N.retic i = v
    · obtain ⟨i,rfl⟩ := f
      rw [(retic i).2.1]
      decide
    have nonleaf : ∀ i, N.leaf i ≠ v := by simpa [leaves] using hv
    rw [(rest v e nonleaf (not_exists.mp f)).2]
    decide
  choose! f hf using exists_child
  have spare : ∃ a, N.arc N.root a ∧ a ≠ f N.root := by
    obtain ⟨⟨u,a⟩,⟨v,b⟩,ne,eq⟩ := card_eq_two.mp hout
    have l := (mem_filter.mp (show (u,a) ∈ N.arcs.filter (fun uv => uv.1 = N.root)
      from eq.symm ▸ (by simp : (u,a) ∈ ({(u,a),(v,b)} : Finset _))))
    have r := (mem_filter.mp (show (v,b) ∈ N.arcs.filter (fun uv => uv.1 = N.root)
      from eq.symm ▸ (by simp : (v,b) ∈ ({(u,a),(v,b)} : Finset _))))
    change (u,a) ∈ N.arcs ∧ u = N.root at l
    change (v,b) ∈ N.arcs ∧ v = N.root at r
    rcases l with ⟨la,rfl⟩
    rcases r with ⟨rb,rfl⟩
    by_cases e : a = f N.root
    · exact ⟨b,rb,fun d => ne (Prod.ext rfl (e.trans d.symm))⟩
    · exact ⟨a,la,e⟩
  obtain ⟨a,ha,ne⟩ := spare
  have ax : a ∈ (insert N.root ret)ᶜ := by
    simp only [mem_compl,mem_insert,ret,mem_image,mem_univ,true_and]
    rintro (eq|⟨i,eq⟩)
    · have d := (mem_filter.mpr ⟨ha,eq⟩ :
        (N.root,a) ∈ N.arcs.filter (fun uv => uv.2 = N.root))
      rw [card_eq_zero.mp hroot] at d
      exact notMem_empty _ d
    · exact noHybrid i (eq.symm ▸ ha)
  have bound : leavesᶜ.card ≤ ((insert N.root ret)ᶜ.erase a).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro v hv
      have u := (hf v hv).2
      apply mem_erase.mpr
      constructor
      · intro eq
        obtain ⟨b,hb⟩ := card_eq_one.mp u
        have x := (mem_filter.mpr ⟨(hf v hv).1,rfl⟩ :
          (v,f v) ∈ N.arcs.filter (fun uv => uv.2 = f v))
        have y := (mem_filter.mpr ⟨ha,eq.symm⟩ :
          (N.root,a) ∈ N.arcs.filter (fun uv => uv.2 = f v))
        rw [hb,mem_singleton] at x y
        exact ne (eq.symm.trans (congrArg f (congrArg Prod.fst (x.trans y.symm))))
      simp only [mem_compl,mem_insert,ret,mem_image,mem_univ,true_and]
      rintro (e|⟨i,e⟩)
      · rw [e,hroot] at u; contradiction
      · rw [← e,(retic i).1] at u; contradiction
    · intro v hv w hw e
      have d := (hf v hv).2
      obtain ⟨a,ha⟩ := card_eq_one.mp d
      have x := (mem_filter.mpr ⟨(hf v hv).1,rfl⟩ :
        (v,f v) ∈ N.arcs.filter (fun uv => uv.2 = f v))
      have y := (mem_filter.mpr ⟨(hf w hw).1,e.symm⟩ :
        (w,f w) ∈ N.arcs.filter (fun uv => uv.2 = f v))
      rw [ha,mem_singleton] at x y
      exact congrArg Prod.fst (x.trans y.symm)
  have nonempty := Finset.card_pos.mpr ⟨a,ax⟩
  rw [card_compl,card_insert_of_notMem noRoot,countR] at nonempty
  rw [card_erase_of_mem ax,card_compl,card_compl,card_insert_of_notMem noRoot,countL,countR] at bound
  simp only [Vertex,Fintype.card_fin] at bound nonempty
  omega

theorem retic_bound {n r : ℕ} (taxa : 2 ≤ n) (N : Network n r) (hN : N.Valid) :
    r < n := by
  exact lt_of_le_of_lt (Nat.le_sub_of_add_le (retic_limit N hN)) (by omega)

private instance finiteNetwork (n r : ℕ) : Finite (Network n r) := by
  let enc (M : Network n r) := (M.root,M.arcs,M.leaf,M.retic,M.parent)
  apply Finite.of_injective enc
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ eq
  simp [enc] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

theorem finiteCandidates (n : ℕ) (taxa : 2 ≤ n) :
    ∃ candidates : List (Candidate n), Exhaustive candidates := by
  let all := (Set.univ : Set (Candidate n)).toFinite.toFinset
  refine ⟨(all.filter fun M => M.2.Valid).toList, ?_, ?_⟩
  · intro M h
    exact (mem_filter.mp (mem_toList.mp h)).2
  · intro r N hN
    refine ⟨⟨⟨r,retic_bound taxa N hN⟩,N⟩, ?_, Equiv.refl _, fun _ => rfl, fun _ _ => Iff.rfl⟩
    rw [mem_toList,mem_filter]
    exact ⟨by simp [all],hN⟩

theorem evaluationBound {n : ℕ} (candidates : List (Candidate n)) (s : ℕ) :
    (stageSchedule s candidates).length *
        (s+1)^2 ≤ s * (s+1)^2 * candidates.length := by
  have len (l : List ℕ) :
      (l.flatMap (fun j => candidates.map fun M => (j+1,M))).length =
        l.length * candidates.length := by
    induction l with
    | nil => simp
    | cons j l ih => simp [ih,add_mul,add_comm]
  unfold stageSchedule
  rw [len,List.length_range,mul_right_comm]

end RMNetwork
