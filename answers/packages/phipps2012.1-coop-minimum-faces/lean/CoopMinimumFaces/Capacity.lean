module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import CoopMinimumFaces.Shelling
public import CoopMinimumFaces.DiskDual

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

variable {g : PlaneMap} {W : Demands} {w : Prices} {A : Region} {u v k i j : ℕ}
  {c : Finset ℕ} {r : Road} {P : Family} {D : Table}


theorem allowed.well (h : allowed W w) (n : ℕ) : wellFormedTable n (metric W w) := by
  refine ⟨fun _ _ => by simp [metric], fun _ _ _ _ => by simp [metric,eq_comm],?_,?_⟩
  · intro i _ j _
    exact sum_nonneg fun s hs => by split; exacts [le_rfl,h s hs]
  intro i _ j _ k _
  unfold metric
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have := h s hs
  split_ifs <;> first | linarith | grind

theorem contribution (s : ℤ × ℤ) (good : s.1 < s.2) (ij : i < j) (wt : ℚ) :
    wt * (switch (band i (j-1 : ℤ)) s.1 s.2 : ℚ) =
      if arc s i = arc s j then 0 else wt := by
  unfold switch band arc
  split_ifs <;> simp
  all_goals exfalso
  all_goals simp only [decide_eq_decide] at *
  all_goals omega

def put (W : Demands) (w : Prices) (P : Family) (e : WeightedEdge) : WeightedEdge :=
  {e with weight := ∑ s ∈ W, w s * (copies (P s.1 s.2) (tag e) : ℚ)}

theorem fresh_source (k : ℕ) : source (loaded g W w P) k = source g k := by
  simp only [source,edgeAt,loaded,List.getElem?_map]
  cases g.edges[k/2]? <;> rfl

theorem fresh_darts : dartSet (loaded g W w P) = dartSet g := by simp [dartSet, loaded]

theorem fresh_next : faceNext (loaded g W w P) = faceNext g := by
  funext k
  unfold faceNext
  simp only [fresh_source]
  rfl

theorem fresh_orbit (k : ℕ) : faceOrbit (loaded g W w P) k = faceOrbit g k := by
  simp only [faceOrbit,fresh_next]
  simp [loaded]

theorem fresh_faces : allFaces (loaded g W w P) = allFaces g := by
  have hr : faceRep (loaded g W w P) = faceRep g := by funext a; simp [faceRep,fresh_orbit]
  simp [allFaces,fresh_darts,hr]

theorem fresh_walk (r : List ℕ) :
    follows (loaded g W w P) u r v ↔ follows g u r v := by
  induction r generalizing u with
  | nil => simp [follows]
  | cons _ _ ih => simp [follows,fresh_darts,fresh_source,ih]

theorem weighted (h : diskEmbedded g) (cost : allowed W w) :
    diskEmbedded (loaded g W w P) := by
  obtain ⟨⟨eg,rot⟩,conn,_,sphere,distinct,names,d,hd,row⟩ := h
  refine ⟨⟨?_,?_⟩,?_,?_,?_,distinct,names,d,by rwa [fresh_darts],?_⟩
  · intro e he
    obtain ⟨e,hg,rfl⟩ := List.mem_map.mp he
    exact eg e hg
  · intro v hv
    refine ⟨(rot v hv).1,fun a => ?_⟩
    rw [fresh_source,fresh_darts]
    exact (rot v hv).2 _
  · intro u hu v hv
    obtain ⟨r,hr⟩ := conn u hu v hv
    exact ⟨r,(fresh_walk _).mpr hr⟩
  · intro e he
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    exact sum_nonneg fun s hs => mul_nonneg (cost s hs) (Nat.cast_nonneg _)
  · rw [fresh_faces]
    simpa [loaded] using sphere
  · rw [fresh_orbit,show source (loaded g W w P) = source g from funext fresh_source]
    exact row

def color (c : Finset ℕ) : ℕ → Bool := fun z => decide (z ∈ c)
def differs (c : Finset ℕ) (t : ℕ × ℕ) : ℚ := if color c t.1 = color c t.2 then 0 else 1

theorem sorted_cost (u v : ℕ) : differs c (sortPair u v) =
    if color c u = color c v then 0 else 1 := by
  rcases le_total u v with h|h
  · rw [sortPair,min_eq_left h,max_eq_right h]; rfl
  rw [sortPair,min_eq_right h,max_eq_left h]
  simp [differs,eq_comm]

theorem charge_put (e : WeightedEdge) :
    edgeCharge c (put W w P e) =
      ∑ s ∈ W, w s * (copies (P s.1 s.2) (tag e) * differs c (tag e)) := by
  simp only [← mul_assoc,← sum_mul,tag,sorted_cost]
  by_cases h : e.left ∈ c <;> by_cases h' : e.right ∈ c <;>
    simp [color,put,edgeCharge,h,h',tag]

theorem Uses.toll (R : Uses (links g) A u v r) :
    (∑ t ∈ (g.edges.map tag).toFinset, (copies r t : ℚ) * differs c t) =
      (changes (color c) r : ℚ) := by
  induction R with
  | @edge x y _ _ e =>
    have mem : sortPair x y ∈ (g.edges.map tag).toFinset := List.mem_toFinset.mpr e
    simp [copies,List.count_cons,ite_mul,sum_ite_eq,mem,sorted_cost,changes]
  | reverse _ ih => exact ih
  | glue _ _ ih jh =>
    simp only [copies,List.map_append,List.count_append,Nat.cast_add,add_mul,sum_add_distrib,
      changes_append] at *
    rw [ih,jh]

theorem loaded_cost (plain : simple g)
    (valid : ∀ ⦃a b⦄, demanded W a b → Uses (links g) A (marks g a) (marks g b) (P a b)) :
    cutCost (loaded g W w P) c = ∑ s ∈ W, w s * (changes (color c) (P s.1 s.2) : ℚ) := by
  let f := fun t => ∑ s ∈ W, w s * (copies (P s.1 s.2) t * differs c t)
  have nd : (g.edges.map tag).Nodup := plain.2
  have q : cutCost (loaded g W w P) c = ∑ t ∈ (g.edges.map tag).toFinset, f t := by
    rw [cut_eq_total,List.sum_toFinset f nd]
    change (((g.edges.map (put W w P)).map (edgeCharge c)).sum) = _
    simp only [List.map_map, Function.comp_def,charge_put,f]
  rw [q]
  unfold f
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [← mul_sum,(valid (a := s.1) (b := s.2) hs).toll]

theorem index_taxon (p : k < g.terminals.length) : taxon g k ∈ g.terminals := by
  rw [taxon,List.getElem?_eq_getElem p]
  exact List.getElem_mem p

theorem index_mark (h : diskEmbedded g) (hi : i < g.terminals.length)
    (hj : j < g.terminals.length) (hk : k < g.terminals.length) :
    (color (gapInterval g i j) (taxon g k) = band i (j-1) k) := by
  have r := interval_index (i := ⟨i,hi⟩) (j := ⟨j,hj⟩) (k := ⟨k,hk⟩)
    h.2.2.2.2.1 rfl
  unfold color band
  rw [decide_eq_decide]
  change taxon g k ∈ gapInterval g i j ↔ i ≤ k ∧ k < j at r
  exact r.trans (by omega)

theorem congr_cuts (h : diskEmbedded g) (hi : i < g.terminals.length)
    (hj : j < g.terminals.length) (sub : c ⊆ g.vertices) :
    feasibleSide g (gapInterval g i j) c ↔
      Traces (last g) (marks g) (band i (j-1 : ℤ)) (color c) := by
  have eq : ∀ k, k < g.terminals.length →
      (color c (taxon g k) = band i (j-1) k ↔
        (taxon g k ∈ c ↔ taxon g k ∈ gapInterval g i j)) := by
    intro k hk
    rw [← index_mark h hi hj hk]
    exact decide_eq_decide
  constructor
  · intro a z uz zm
    have hk : z.toNat < g.terminals.length := by unfold last at zm; omega
    have t := index_taxon hk
    have e := (eq _ hk).mpr (by rw [← a.2,mem_inter,List.mem_toFinset]; simp [t])
    rwa [Int.toNat_of_nonneg uz] at e
  intro hx
  refine ⟨sub,?_⟩
  ext v
  by_cases vg : v ∈ g.terminals
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp vg
    have e := hx k (by omega) (by unfold last; omega)
    simp only [marks,Int.toNat_natCast] at e
    have z := (eq k hk).mp e
    rw [taxon,List.getElem?_eq_getElem hk,Option.getD_some] at z
    simp [List.getElem_mem hk,z]
  have no : v ∉ gapInterval g i j := by
    simp only [gapInterval,List.mem_toFinset]
    exact fun a => vg (List.mem_of_mem_drop (List.mem_of_mem_take a))
  simp [vg,no]

theorem Tight.install (h : diskEmbedded g) (plain : simple g)
    (b : Bounded (last g) (demanded W)) (hw : allowed W w)
    (routes : Tight (links g) g.vertices (last g) (marks g) (demanded W)) :
    ∃ P, diskEmbedded (loaded g W w P) ∧ cutRealizes (loaded g W w P) (metric W w) := by
  obtain ⟨R,valid,lifts⟩ := routes
  refine ⟨R,weighted h hw,?_⟩
  intro i hi j hj ij
  change i < g.terminals.length at hi
  change j < g.terminals.length at hj
  let f := band i (j-1 : ℤ)
  have hf : BandColor (last g) f := ⟨i,(j-1 : ℤ),false,fun _ _ _ => by simp [f]⟩
  obtain ⟨z,zr,fit⟩ := lifts _ hf
  let side := g.vertices.filter fun a => z a = true
  have col : ∀ a ∈ (g.vertices : Set ℕ), color side a = z a := by
    intro a ha
    change a ∈ g.vertices at ha
    simp [color,side,ha]
  have term : ∀ p, 0 ≤ p → p ≤ last g → marks g p ∈ g.vertices := by
    intro p u x
    exact h.2.2.2.2.2.1 _ (index_taxon (by unfold last at x; omega))
  have feasible : feasibleSide g (gapInterval g i j) side :=
    (congr_cuts h hi hj (filter_subset _ _)).mpr
      (fun p u x => (col _ (term _ u x)).trans (zr _ u x))
  have eq : cutCost (loaded g W w R) side = metric W w i j := by
    rw [loaded_cost plain valid]
    refine sum_congr rfl fun s hs => ?_
    have e : demanded W s.1 s.2 := hs
    rw [(valid e).congr col,fit e]
    exact contribution s (b e).2.1 ij _
  refine ⟨side,⟨feasible,?_⟩,eq⟩
  intro other ho
  have tr := (congr_cuts (c := other) h hi hj ho.1).mp ho
  rw [eq,loaded_cost plain valid]
  refine sum_le_sum fun s hs => ?_
  have e : demanded W s.1 s.2 := hs
  obtain ⟨u,ab,v⟩ := b e
  rw [← contribution s ab ij]
  apply mul_le_mul_of_nonneg_left _ (hw s hs)
  have cost := (valid e).cost (color other)
  rw [tr _ u (by omega),tr _ (by omega) v] at cost
  exact Nat.cast_le.mpr cost

end Filling

end
end CoopMinimumFaces
