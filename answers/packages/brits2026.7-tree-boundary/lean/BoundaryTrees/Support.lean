module

public import BoundaryTrees.Shapes
public import BoundaryTrees.Global

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

variable {o : X} {t' : TreeSplits X o}

lemma Law.accept_id (h : D.strict = false) : D.accepts identity :=
  ⟨allowed_id _ _,by simp [h]⟩

lemma split_one (s : Finset X) : splitSpectrum one s = identity := by
  funext k
  simp [splitSpectrum,restore,index,walsh,one,identity]

lemma split_one_ext (ha : trimmed S a) (m : s.Nonempty) :
    splitSpectrum (extend one S a) s = a s := by
  funext k
  rw [Proof.extract _ healthy_one _ _ ha _ m,split_one,identity,one_mul]

lemma in_supported : s ∈ supported Q ↔ s.Nonempty ∧ splitSpectrum Q s ≠ identity := by
  classical
  simp [supported]

lemma trim_necessary (prop : ∀ s ∈ S, s.Nonempty) (k : Q ∈ D.slice S one) :
    supported Q ⊆ S := by
  obtain ⟨a,h,rfl⟩ := k
  intro s hs
  obtain ⟨m,f⟩ := in_supported.mp hs
  by_contra n
  exact f ((split_one_ext (h.trimmed prop) m).trans ((h s).out n))

lemma restrict_atoms (z : ∀ r, r ≠ 0 → outside univ r → index Q r = 0) (h : supported Q ⊆ S)
    (ne : r ≠ 0) (f : outside S r) : index Q r = 0 := by
  by_cases k : outside univ r
  · exact z r ne k
  unfold outside at k
  push Not at k
  obtain ⟨s,_,d,rfl⟩ := k
  have m : s.Nonempty := by
    by_contra b
    exact ne (funext fun x => by simp [atom,show x ∉ s from fun l => b ⟨x,l⟩])
  have u : splitSpectrum Q s = identity := by
    by_contra b
    exact f s (h (in_supported.mpr ⟨m,b⟩)) d rfl
  rw [← split_one s] at u
  rw [(split_eq _ _ _).mp u d (fun e => ne (by rw [e,atom_zero]))]
  simp [index,walsh,one]

omit [Fintype X] in
lemma subset_outside (z : outside T r) (k : S ⊆ T) : outside S r :=
  fun s hs => z s (k hs)

lemma criterion (h : D.strict = false) (q : healthy Q) :
    Q ∈ D.slice t'.sides one ↔
    (∀ r, r ≠ 0 → outside univ r → index Q r = 0) ∧ supported Q ⊆ t'.sides ∧
    ∀ s ∈ supported Q, D.accepts (splitSpectrum Q s) := by
  constructor
  · intro b
    have n := trim_necessary t'.nonempty b
    obtain ⟨i,j⟩ := (Proof.target D _ t' Q q).mp b
    exact ⟨fun r nz f => i r nz (subset_outside f (subset_univ _)),n,fun _ g => j _ (n g)⟩
  rintro ⟨z,n,f⟩
  refine (Proof.target D _ t' Q q).mpr ⟨fun _ nz l => restrict_atoms z n nz l,fun s hs => ?_⟩
  by_cases g : splitSpectrum Q s = identity
  · rw [g];exact Law.accept_id h
  exact f _ (in_supported.mpr ⟨t'.nonempty _ hs,g⟩)

def common (u v : TreeSplits X o) : TreeSplits X o where
  sides := u.sides ∩ v.sides
  nonempty s m := u.nonempty s (mem_inter.mp m).1
  noAnchor s m := u.noAnchor s (mem_inter.mp m).1
  compatible s m t k := u.compatible s (mem_inter.mp m).1 t (mem_inter.mp k).1
  terminalSplit x := mem_inter.mpr ⟨u.terminalSplit x,v.terminalSplit x⟩

lemma tree_healthy (h : Q ∈ D.slice t'.sides one) : healthy Q := by
  obtain ⟨a,k,rfl⟩ := h
  exact healthy_one.extend t'.sides (fun _ m => ((k _).in m).1.1)

/-- `cor:shared` The common-contraction model for trees with unit spectra allowed. -/
theorem Proof.tree_intersection {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (D : Law) (h : D.strict = false) (u v : TreeSplits X o) :
    D.slice u.sides one ∩ D.slice v.sides one = D.slice (u.sides ∩ v.sides) one := by
  ext Q
  let j := common u v
  change (Q ∈ D.slice u.sides one ∧ Q ∈ D.slice v.sides one) ↔ Q ∈ D.slice j.sides one
  constructor
  · rintro ⟨b,c⟩
    have q := tree_healthy b
    obtain ⟨z,n,f⟩ := (criterion h q).mp b
    exact (criterion h q).mpr ⟨z,subset_inter n ((criterion h q).mp c).2.1,f⟩
  intro b
  have q := tree_healthy b
  obtain ⟨z,n,f⟩ := (criterion h q).mp b
  exact ⟨(criterion h q).mpr ⟨z,n.trans inter_subset_left,f⟩,
    (criterion h q).mpr ⟨z,n.trans inter_subset_right,f⟩⟩

end
end BoundaryTrees
