module
public import GeodesicSharing.Blocks
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {X : Finset V} {d : Dist} {E F : Finset Pair} {G H : Network} {B : Finset (Finset Pair)}

theorem len_mono (s : G ⊆ H) : len G ≤ len H :=
  sum_le_sum_of_subset s

theorem len_subadd (G H : Network) : len (G ∪ H) ≤ len G + len H := by
  rw [len_eq,len_eq,len_eq,← ENNReal.coe_add,ENNReal.coe_le_coe]
  exact mass_subadd G H

theorem len_biUnion {ι : Type} (A : Finset ι) (P : ι → Network) :
    len (A.biUnion P) ≤ ∑ i ∈ A, len (P i) := by
  induction A using Finset.induction_on with
  | empty => simp [len]
  | @insert i A n ih =>
    rw [biUnion_insert,sum_insert n]
    exact (len_subadd ..).trans (add_le_add_right ih _)

theorem len_blocks (hd : validMetric X d) (s : E ⊆ pairs X) (h : realizes d E G)
    (v : Finset Pair → ℝ≥0∞)
    (k : ∀ C ∈ blocks d E, ∀ J ⊆ G, realizes d C J → v C ≤ len J) :
    ∑ C ∈ blocks d E, v C ≤ len G := by
  obtain ⟨f,sep⟩ := separate G
  obtain ⟨P,r⟩ := choose_routes f h
  let U := fun C : Finset Pair => C.biUnion P
  have i (C) (m : C ∈ blocks d E) : U C ⊆ G ∧ realizes d C (U C) := r.take h (block_sub m)
  calc
    _ ≤ ∑ C ∈ blocks d E, len (U C) := sum_le_sum fun C m => k C m _ (i C m).1 (i C m).2
    _ = len ((blocks d E).biUnion U) := (sum_biUnion (r.disjoint h sep hd s)).symm
    _ ≤ len G := len_mono (biUnion_subset_iff_forall_subset.mpr fun C m => (i C m).1)

theorem host_le (s : G ⊆ H) (h : realizes d E G) : hostOpt H d E ≤ len G :=
  sInf_le ⟨G,s,h,rfl⟩

theorem opt_host (H : Network) : opt d E ≤ hostOpt H d E := by
  apply le_sInf
  rintro _ ⟨G,_,r,rfl⟩
  exact opt_le r

theorem host_exists (h : realizes d E H) :
    ∃ G ⊆ H, realizes d E G ∧ len G = hostOpt H d E := by
  let U := H.powerset.filter (realizes d E)
  obtain ⟨G,m,k⟩ := exists_min_image U len ⟨H,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨i,r⟩ := mem_filter.mp m
  have s := mem_powerset.mp i
  refine ⟨G,s,r,le_antisymm ?_ (host_le s r)⟩
  apply le_sInf
  rintro _ ⟨T,i,v,rfl⟩
  exact k T (mem_filter.mpr ⟨mem_powerset.mpr i,v⟩)

theorem host_cover (h : realizes d E H)
    (s : ∀ C ∈ B, C ⊆ E)
    (w : ∀ G, (∀ C ∈ B, ∀ p ∈ C, WalkLen G p.1 p.2 (d p.1 p.2)) →
      ∀ p ∈ E, WalkLen G p.1 p.2 (d p.1 p.2)) :
    hostOpt H d E ≤ ∑ C ∈ B, hostOpt H d C := by
  have a (C) (m : C ∈ B) := host_exists (h.sub (s C m))
  choose! P sub r eq using a
  have b : B.biUnion P ⊆ H := biUnion_subset_iff_forall_subset.mpr sub
  have k := restrict h (Subset.rfl : E ⊆ E) b (w _ fun C m _ i =>
    (realized_walk (r C m) i).mono (subset_biUnion_of_mem P m))
  exact (host_le b k).trans ((len_biUnion B P).trans_eq (sum_congr rfl eq))

theorem relabel (hd : validMetric X d) (s : E ⊆ pairs X) (h : realizes d E G)
    (n : Point → V) (r : V → Point) (fix : ∀ x ∈ X, n (place X d x) = x)
    (inv : ∀ v ∈ vertices G, r (n (potential X d E G v)) = potential X d E G v) :
    ∃ H, Positive H ∧ Fits r H ∧ len H ≤ len G ∧
      ∀ p ∈ E, WalkLen H p.1 p.2 (d p.1 p.2) := by
  let w : Edge → ℝ≥0 := fun e => e.2.2
  have safe : Safe (potential X d E G) w G := potential_fits s
  obtain ⟨H,g,l,k,_,t⟩ := move safe n inv
  refine ⟨H,g,l,by rw [len_eq,len_eq,ENNReal.coe_le_coe];exact k,?_⟩
  intro p i
  obtain ⟨T,u,j,eq⟩ := trace_of_dist (h.2.2 p i)
  have a := j.send (n ∘ potential X d E G) (w := w) fun _ m => t _ (u m)
  change WalkLen H (n (potential X d E G p.1)) (n (potential X d E G p.2)) (mass T) at a
  rw [potential_eq hd s h (term1 i),potential_eq hd s h (term2 i),
    fix _ (terminals_sub s (term1 i)),fix _ (terminals_sub s (term2 i)),eq] at a
  exact a

theorem opt_cover (hd : validMetric X d) (he : E ⊆ pairs X)
    (s : ∀ C ∈ B, C ⊆ E)
    (w : ∀ G, (∀ C ∈ B, ∀ p ∈ C, WalkLen G p.1 p.2 (d p.1 p.2)) →
      ∀ p ∈ E, WalkLen G p.1 p.2 (d p.1 p.2)) :
    opt d E ≤ ∑ C ∈ B, opt d C := by
  have a (C) (m : C ∈ B) := local_size X d hd C ((s C m).trans he)
  choose! P g eq _ using a
  let f C := potential X d C (P C)
  let U := B.biUnion fun C => (vertices (P C)).image (f C)
  obtain ⟨W,b,j⟩ := fresh X U.card
  obtain ⟨n,r,fix,inv⟩ := name_space U _ hd.inj b.ge j
  have k (C) (m : C ∈ B) := relabel hd ((s C m).trans he) (g C m) n r
    (fun x i => (fix x i).1) (fun v h =>
      (inv _ (mem_biUnion.mpr ⟨C,m,mem_image_of_mem (f C) h⟩)).2)
  choose! Q pos fit cost walk using k
  have h : Fits r (B.biUnion Q) := by
    intro e m
    obtain ⟨C,i,u⟩ := mem_biUnion.mp m
    exact fit C i e u
  have p : Positive (B.biUnion Q) := by
    intro e m
    obtain ⟨C,i,u⟩ := mem_biUnion.mp m
    exact pos C i e u
  have t := realize_of_walks (E := E) (d := d) p
    (fun x i y u => h.lower hd (terminals_sub he u)
      (fix _ (terminals_sub he i)).2 (fix _ (terminals_sub he u)).2)
    (w _ fun C m q i => (walk C m q i).mono (subset_biUnion_of_mem Q m))
  exact (opt_le t).trans ((len_biUnion B Q).trans
    (sum_le_sum fun C i => (cost C i).trans_eq (eq C i)))

theorem on_blocks (hd : validMetric X d)
    (h : ∀ C ∈ blocks d (underlying X d), ∀ p ∈ C, WalkLen G p.1 p.2 (d p.1 p.2)) :
    ∀ p ∈ pairs X, WalkLen G p.1 p.2 (d p.1 p.2) := by
  apply all_walks hd
  intro p i
  obtain ⟨C,m,j⟩ := block_cover d i
  exact h C m p j

theorem decompose (X : Finset V) (d : Dist) (hd : validMetric X d) :
    opt d (pairs X) = ∑ c ∈ blocks d (underlying X d), opt d c := by
  refine le_antisymm (opt_cover hd Subset.rfl
    (fun _ m => (block_sub m).trans underlying_sub) (fun _ => on_blocks hd)) ?_
  apply le_sInf
  rintro _ ⟨G,r,rfl⟩
  exact len_blocks hd underlying_sub (r.sub underlying_sub) _ (fun _ _ _ _ t => opt_le t)

theorem host_decompose (X : Finset V) (d : Dist) (hd : validMetric X d)
    (H : Network) (hr : realizes d (pairs X) H) :
    hostOpt H d (pairs X) = ∑ c ∈ blocks d (underlying X d), hostOpt H d c := by
  refine le_antisymm (host_cover hr
    (fun _ m => (block_sub m).trans underlying_sub) (fun _ => on_blocks hd)) ?_
  apply le_sInf
  rintro _ ⟨G,s,r,rfl⟩
  exact len_blocks hd underlying_sub (r.sub underlying_sub) _ (fun _ _ _ i t => host_le (i.trans s) t)

end GeodesicSharing
