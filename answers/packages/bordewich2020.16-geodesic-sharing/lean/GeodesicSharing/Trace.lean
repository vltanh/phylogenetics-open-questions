module
public import GeodesicSharing.Defs
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

def mass (S : Network) : ℝ≥0 := ∑ e ∈ S, e.2.2
def Positive (G : Network) := ∀ e ∈ G, 0 < e.2.2
def Links (e : Edge) (x y : V) :=
  (e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)

inductive Trace : V → V → Network → Prop
  | nil (x) : Trace x x ∅
  | step {x y z S e} : Links e x y → e ∉ S → Trace y z S → Trace x z (insert e S)

variable {x y z u v : V} {e : Edge} {G S T : Network} {a b : ℝ≥0}

theorem len_eq (S : Network) : len S = (mass S : ℝ≥0∞) :=
  (ENNReal.ofNNReal_finsetSum S (fun e => e.2.2)).symm

theorem mass_mono (s : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg s fun _ _ _ => bot_le

theorem mass_strict (h : Positive T) (s : S ⊂ T) : mass S < mass T := by
  have p : (T \ S).Nonempty := sdiff_nonempty.mpr s.2
  have t : 0 < mass (T \ S) := sum_pos (fun _ m => h _ (mem_sdiff.mp m).1) p
  have k : mass (T \ S) + mass S = mass T := sum_sdiff s.1
  exact k ▸ lt_add_of_pos_left _ t

theorem mass_insert (m : e ∉ S) : mass (insert e S) = e.2.2 + mass S := sum_insert m

@[simp] theorem mass_empty : mass ∅ = 0 := by simp [mass]

theorem mass_union (d : Disjoint S T) : mass (S ∪ T) = mass S + mass T := sum_union d

theorem mass_subadd (S T) : mass (S ∪ T) ≤ mass S + mass T := by
  have p : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter ..
  exact p ▸ self_le_add_right ..

theorem Links.symm (l : Links e x y) : Links e y x := Or.symm l

theorem Links.member (l : Links e x y) (m : e ∈ G) : (x,y,e.2.2) ∈ G ∨ (y,x,e.2.2) ∈ G := by
  rcases e with ⟨i,j,w⟩
  simp only [Links] at l
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl m
  exact .inr m

theorem WalkLen.mono (h : WalkLen S x y a) (s : S ⊆ G) : WalkLen G x y a := by
  induction h with
  | nil => exact .nil _
  | step m _ ih => exact .step (m.imp (fun p => s p) (fun p => s p)) ih

theorem WalkLen.add (p : WalkLen G x y a) (q : WalkLen G y z b) :
    WalkLen G x z (a+b) := by
  induction p with
  | nil => simpa using q
  | step m _ ih => rw [add_assoc];exact .step m (ih q)

theorem WalkLen.single (m : (x,y,a) ∈ G ∨ (y,x,a) ∈ G) : WalkLen G x y a := by
  simpa using WalkLen.step m (.nil _)

theorem WalkLen.rev (p : WalkLen G x y a) : WalkLen G y x a := by
  induction p with
  | nil => exact .nil _
  | step m _ ih => rw [add_comm];exact ih.add (.single m.symm)

theorem Trace.walk (t : Trace x y S) (s : S ⊆ G) : WalkLen G x y (mass S) := by
  induction t with
  | nil => rw [mass_empty];exact .nil _
  | step l m _ ih =>
    rw [mass_insert m]
    exact .step (l.member (s (mem_insert_self ..))) (ih ((subset_insert ..).trans s))

theorem Trace.add (p : Trace x y S) (q : Trace y z T) (d : Disjoint S T) :
    Trace x z (S ∪ T) := by
  induction p with
  | nil => rwa [empty_union]
  | @step x y v U e l m _ ih =>
    obtain ⟨n,h⟩ := disjoint_insert_left.mp d
    rw [insert_union]
    exact .step l (by simp [m,n]) (ih q h)

theorem Trace.single (l : Links e x y) : Trace x y {e} := .step l (by simp) (.nil _)

theorem Trace.rev (p : Trace x y S) : Trace y x S := by
  induction p with
  | nil => exact .nil _
  | step l m _ ih =>
    simpa [union_comm] using ih.add (Trace.single l.symm) (disjoint_singleton_right.mpr m)

theorem mem_vertices : x ∈ vertices S ↔ ∃ e ∈ S, e.1 = x ∨ e.2.1 = x := by
  simp [vertices]
  grind

@[simp] theorem vertices_empty : vertices ∅ = ∅ := by simp [vertices]

theorem vertices_mono (s : S ⊆ T) : vertices S ⊆ vertices T :=
  fun _ m => mem_vertices.mpr (by obtain ⟨e,p,k⟩ := mem_vertices.mp m;exact ⟨e,s p,k⟩)

theorem Links.vertex (l : Links e x y) (m : e ∈ S) : x ∈ vertices S :=
  mem_vertices.mpr ⟨e,m,l.imp And.left And.right⟩

theorem Trace.ends (p : Trace x y S) (n : S.Nonempty) : x ∈ vertices S ∧ y ∈ vertices S := by
  have k {x y S} (p : Trace x y S) (n : S.Nonempty) : x ∈ vertices S := by
    cases p with
    | nil => simp at n
    | step l _ _ => exact l.vertex (mem_insert_self ..)
  exact ⟨k p n,k p.rev n⟩

theorem Trace.split (p : Trace x y S) (m : z ∈ vertices S) :
    ∃ L R : Network, Trace x z L ∧ Trace z y R ∧ Disjoint L R ∧ S = L ∪ R := by
  induction p with
  | nil => simp at m
  | @step x v y U e l n t ih =>
    by_cases q : z ∈ vertices U
    · obtain ⟨L,R,a,b,c,rfl⟩ := ih q
      have k := not_or.mp (mt mem_union.mpr n)
      exact ⟨insert e L,R,.step l k.1 a,b,disjoint_insert_left.mpr ⟨k.2,c⟩,(insert_union ..).symm⟩
    obtain ⟨f,b,g⟩ := mem_vertices.mp m
    have fe : f = e := (mem_insert.mp b).resolve_right fun a => q (mem_vertices.mpr ⟨_,a,g⟩)
    subst f
    have zt : z = x ∨ z = v := by unfold Links at l;grind
    rcases zt with rfl|rfl
    · exact ⟨∅,_,.nil _,.step l n t,disjoint_empty_left ..,(empty_union _).symm⟩
    exact ⟨{e},U,.single l,t,disjoint_singleton_left.mpr n,by simp⟩

theorem WalkLen.trace (p : WalkLen G x y a) :
    ∃ S ⊆ G, Trace x y S ∧ mass S ≤ a := by
  induction p with
  | nil => exact ⟨∅,empty_subset _,.nil _,le_of_eq mass_empty⟩
  | @step x y z r b h _ ih =>
    obtain ⟨e,m,l,w⟩ : ∃ e ∈ G, Links e x y ∧ e.2.2 = r := by
      rcases h with t|t
      · exact ⟨_,t,.inl ⟨rfl,rfl⟩,rfl⟩
      exact ⟨_,t,.inr ⟨rfl,rfl⟩,rfl⟩
    obtain ⟨S,s,g,k⟩ := ih
    by_cases u : e ∈ S
    · obtain ⟨L,R,_,c,_,eq⟩ := g.split (l.vertex u)
      have sub : R ⊆ S := by rw [eq];exact subset_union_right
      exact ⟨R,sub.trans s,c,(mass_mono sub).trans (k.trans le_add_self)⟩
    exact ⟨insert e S,insert_subset m s,.step l u g,by rw [mass_insert u,w];gcongr⟩

end GeodesicSharing
