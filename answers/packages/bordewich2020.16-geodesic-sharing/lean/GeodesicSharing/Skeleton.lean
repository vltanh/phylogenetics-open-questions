module
public import GeodesicSharing.Flip
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y : V} {G : Network} {a : ℝ≥0} {i : ℕ} {E : Finset Pair}

theorem on_skeleton {e : Edge} (m : e ∈ skeleton D) :
    survives D e.1 ∧ survives D e.2.1 ∧ e.1 ≠ e.2.1 ∧ e.2.2 = hamming D.w e.1 e.2.1 := by
  obtain ⟨p,k,rfl⟩ := mem_image.mp m
  have s := (mem_filter.mp k).1
  obtain ⟨a,b,_⟩ := mem_pairs.mp s
  exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2,pair_ne s,rfl⟩

theorem skeleton_positive (D : SplitData) : Positive (skeleton D) := by
  intro e m
  obtain ⟨a,b,k,t⟩ := on_skeleton m
  rw [t]
  exact ham_pos D a.1 b.1 k

theorem skeleton_lower (p : WalkLen (skeleton D) x y a) : hamming D.w x y ≤ a := by
  induction p with
  | nil => simp
  | @step x y z r b h _ ih =>
    have eq : hamming D.w x y = r := by
      rcases h with m|m
      · exact (on_skeleton m).2.2.2.symm
      exact (ham_symm ..).trans (on_skeleton m).2.2.2.symm
    exact (ham_tri ..).trans (add_le_add eq.le ih)

theorem skeleton_edge (hx : survives D x) (hy : survives D y) (h : delta x y = {i}) :
    (x,y,hamming D.w x y) ∈ skeleton D ∨ (y,x,hamming D.w x y) ∈ skeleton D := by
  let U := D.coords.powerset.filter (survives D)
  have a : x ∈ U := mem_filter.mpr ⟨mem_powerset.mpr hx.1,hx⟩
  have b : y ∈ U := mem_filter.mpr ⟨mem_powerset.mpr hy.1,hy⟩
  have n : x ≠ y := by rintro rfl;have t := congrArg Finset.card h;simp at t
  rcases pair_lt a b n with m|m
  · exact .inl (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨m,by simp [h]⟩,rfl⟩)
  have k : delta y x = {i} := (delta_symm ..).trans h
  rw [ham_symm D.w x y]
  exact .inr (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨m,by simp [k]⟩,rfl⟩)

theorem skeleton_walk {x y : V} (hx : survives D x) (hy : survives D y) :
    WalkLen (skeleton D) x y (hamming D.w x y) := by
  by_cases n : x = y
  · rw [n,ham_self]
    exact .nil _
  obtain ⟨j,m,h⟩ := next_alive hx hy n
  have t := turn_delta x j
  have s : delta x (turnBit x j) ⊆ delta x y := by rw [t];exact singleton_subset_iff.mpr m
  rw [← ham_add D.w s]
  exact .step (skeleton_edge hx h t) (skeleton_walk h hy)
termination_by (delta x y).card
decreasing_by
  rw [turn_erase m]
  exact card_erase_lt_of_mem m

theorem surviving_dist (D : SplitData) (a b : V) (ha : survives D a) (hb : survives D b) :
    distIn (skeleton D) a b = (hamming D.w a b : ℝ≥0∞) :=
  le_antisymm (skeleton_walk ha hb).bound (le_dist_iff.mpr fun _ w => skeleton_lower w)

theorem skeleton_path (hx : survives D x) (hy : survives D y) :
    ∃ S ⊆ skeleton D, WalkLen S x y (hamming D.w x y) ∧ mass S = hamming D.w x y := by
  obtain ⟨S,h,t,e⟩ := trace_of_dist (surviving_dist D x y hx hy)
  exact ⟨S,h,e ▸ t.walk Subset.rfl,e⟩

theorem skeleton_realizes (D : SplitData) : realizes (hamming D.w) (pairs D.X) (skeleton D) :=
  realize_of_walks (skeleton_positive D) (fun _ _ _ _ =>
    le_dist_iff.mpr fun _ w => skeleton_lower w) fun _ m =>
      skeleton_walk (terminal_alive (mem_pairs.mp m).1) (terminal_alive (mem_pairs.mp m).2.1)

theorem in_host (s : G ⊆ skeleton D)
    (h : ∀ p ∈ E, WalkLen G p.1 p.2 (hamming D.w p.1 p.2)) :
    realizes (hamming D.w) E G :=
  realize_of_walks (fun _ m => skeleton_positive D _ (s m))
    (fun _ _ _ _ => le_dist_iff.mpr fun _ w => skeleton_lower (w.mono s)) h

end GeodesicSharing
