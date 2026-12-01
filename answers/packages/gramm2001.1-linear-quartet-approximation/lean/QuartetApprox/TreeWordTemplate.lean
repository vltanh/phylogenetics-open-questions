module
public import QuartetApprox.TreeWordPredictValue
@[expose] public section
namespace QuartetApprox.TreeWordTemplate

def FaithfulOn (G : Finset Nat) (g : Nat → Nat) : Prop :=
  ∀ x∈G,∀ y∈G,g x=g y ↔ x=y
def rename (g : Nat → Nat) (t : Tree Nat) := substitute (fun x => .tip (g x)) t
@[simp] theorem rename_tip (g : Nat → Nat) (x : Nat) : rename g (.tip x)=.tip (g x) := rfl
@[simp] theorem rename_fork (g : Nat → Nat) (l r : Tree Nat) :
    rename g (.fork l r)=.fork (rename g l) (rename g r) := rfl

theorem labels_rename (g : Nat → Nat) (t : Tree Nat) : (labels (rename g t))=(labels t).map g := by
  simp only [rename,labels_substitute,labels,← List.map_eq_flatMap]

theorem clade_rename (g : Nat → Nat) (t : Tree Nat) : clade (rename g t)=(clade t).image g := by
  ext x
  simp [clade,labels_rename]

theorem image_eq_iff (G : Finset Nat) (g : Nat → Nat) (faithful : FaithfulOn G g)
    (u v : Finset Nat) (hu : u⊆G) (hv : v⊆G) : u.image g=v.image g ↔ u=v := by
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      have hm : g x∈v.image g := by rw [← h]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
      exact ((faithful y (hv hy) x (hu hx)).mp he) ▸ hy
    · intro hx
      have hm : g x∈u.image g := by rw [h]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
      exact ((faithful y (hu hy) x (hv hx)).mp he) ▸ hy
  · intro h; rw [h]

theorem edgeNames_rename (g : Nat → Nat) (t : Tree Nat) :
    edgeNames (rename g t)=(edgeNames t).map (fun e => e.image g) := by
  induction t with
  | tip x => simp [edgeNames]
  | fork l r hl hr =>
    simp only [rename_fork,edgeNames,List.map_cons,List.map_append,hl,hr]
    congr 1
    exact clade_rename g (.fork l r)

/-- Finite injectivity on the actual template domain suffices for every
edge comparison in the original graftAt definition. -/
theorem rename_graft (G : Finset Nat) (g : Nat → Nat) (faithful : FaithfulOn G g)
    (e : Finset Nat) (he : e⊆G) (x : Nat) (t : Tree Nat) (ht : clade t⊆G) :
    graftAt (e.image g) (g x) (rename g t)=rename g (graftAt e x t) := by
  induction t with
  | tip y =>
    have hy : y∈G := ht (by simp)
    have heq : e.image g={g y} ↔ e={y} := by
      simpa only [Finset.image_singleton] using image_eq_iff G g faithful e {y} he (by simpa using hy)
    by_cases h : e={y}
    · subst e
      simp only [rename_tip,graftAt,Finset.image_singleton,ite_true,rename_fork]
    · have h' : e.image g≠{g y} := fun h' => h (heq.mp h')
      simp only [rename_tip,graftAt,h,h',ite_false]
  | fork l r hl hr =>
    have htl : clade l⊆G := fun y hy => ht (by simp only [clade_fork,Finset.mem_union]; exact Or.inl hy)
    have htr : clade r⊆G := fun y hy => ht (by simp only [clade_fork,Finset.mem_union]; exact Or.inr hy)
    have heq : e.image g=clade (.fork (rename g l) (rename g r)) ↔ e=clade (.fork l r) := by
      rw [← rename_fork,clade_rename]
      exact image_eq_iff G g faithful e _ he ht
    by_cases h : e=clade (.fork l r)
    · have h' := heq.mpr h
      subst e
      simp only [rename_fork,graftAt,h',ite_true,rename_tip]
    · have h' : e.image g≠clade (.fork (rename g l) (rename g r)) := fun h' => h (heq.mp h')
      simp only [rename_fork,graftAt,h,h',ite_false]
      rw [hl htl,hr htr]

theorem graft_subset (G e : Finset Nat) (x : Nat) (hx : x∈G) (t : Tree Nat) (ht : clade t⊆G) :
    clade (graftAt e x t)⊆G := by
  induction t with
  | tip y =>
    by_cases h : e={y}
    · simp only [graftAt,h,ite_true,clade_fork,clade_tip,Finset.union_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hx,ht (by simp)⟩
    · simpa only [graftAt,h,ite_false] using ht
  | fork l r hl hr =>
    have htl : clade l⊆G := fun y hy => ht (by simp only [clade_fork,Finset.mem_union]; exact Or.inl hy)
    have htr : clade r⊆G := fun y hy => ht (by simp only [clade_fork,Finset.mem_union]; exact Or.inr hy)
    by_cases h : e=clade (.fork l r)
    · simp only [graftAt,h,ite_true,clade_fork,clade_tip,Finset.union_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hx,htl,htr⟩
    · have h' : e≠clade l∪clade r := by simpa only [clade_fork] using h
      simpa only [graftAt,h,h',ite_false,clade_fork,Finset.union_subset_iff] using And.intro (hl htl) (hr htr)

/-- A fixed finite template's grafted triplet table is exactly the
original grafted tree's tag after faithful input-label substitution. -/
theorem graft_tag (G : Finset Nat) (g : Nat → Nat) (faithful : FaithfulOn G g)
    (e : Finset Nat) (he : e⊆G) (x a b c : Nat) (hx : x∈G) (ha : a∈G) (hb : b∈G) (hc : c∈G)
    (t : Tree Nat) (ht : clade t⊆G) :
    tag (graftAt (e.image g) (g x) (rename g t)) ([a,b,c].map g)=tag (graftAt e x t) [a,b,c] := by
  rw [rename_graft G g faithful e he x t ht]
  change rootTag (substitute (fun y => .tip (g y)) (graftAt e x t)) (g a) (g b) (g c)=
    rootTag (graftAt e x t) a b c
  apply rootTag_relabel
  intro y hy z hz
  have hyG := graft_subset G e x hx t ht ((mem_clade y _).mpr hy)
  have hzG : z∈G := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  exact faithful y hyG z hzG

end QuartetApprox.TreeWordTemplate
