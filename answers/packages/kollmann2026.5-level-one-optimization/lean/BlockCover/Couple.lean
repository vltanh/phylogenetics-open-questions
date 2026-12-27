module

public import BlockCover.Portfolio

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {N M : Network} {s c : Bool} {σ : Perm}

def Fits (c s : Bool) (x y : ℕ) (T : Network) (left : Bool) : Prop :=
  s = true → (left = true → x ∈ T.leaves) ∧
    (left = false → y ∈ T.leaves ∧ (c = true → x ∉ T.leaves))

instance fits_dec (c s : Bool) (x y : ℕ) (T : Network) (left : Bool) :
    Decidable (Fits c s x y T left) := by unfold Fits;infer_instance

structure Couple (B : Network) (x y : ℕ) (c : Bool) : Prop where
  binary : B.Binary
  ne : x ≠ y
  ports : B.leaves = {x,y}
  play (left : Bool) : ∃ S, MinimalReduction B S ∧
    ∀ T, B.TreeDisplay T → ∀ s, Fits c s x y T left → Reduced B T S s
  test : ∃ T, B.TreeDisplay T ∧ x ∈ T.leaves ∧ y ∈ T.leaves ∧
    ∀ S, MinimalReduction B S → Reduced B T S true → c = true → wins B S = x

lemma wins_ren (h : B.Binary) (σ : Perm) (S : List Pair) :
    wins (B.ren σ) (S.map (act σ)) = σ (wins B S) := by rw [wins,h.ren_reduce];rfl

lemma Couple.rename (h : Couple B x y c) (σ : Perm) :
    Couple (B.ren σ) (σ x) (σ y) c := by
  refine ⟨h.binary.ren σ,σ.injective.ne h.ne,by simp [ren_leaves,h.ports],?_,?_⟩
  · intro left
    obtain ⟨O,m,k⟩ := h.play left
    refine ⟨_,m.rename h.binary σ,?_⟩
    intro T d s f
    obtain ⟨M,t,rfl⟩ := d.pull h.binary
    rw [reduced_ren h.binary (t.binary h.binary)]
    exact k M t s (by simpa only [Fits,ren_leaf] using f)
  obtain ⟨T,d,hx,hy,k⟩ := h.test
  refine ⟨_,d.rename h.binary σ,(ren_leaf σ).mpr hx,(ren_leaf σ).mpr hy,?_⟩
  intro S m r l
  obtain ⟨O,u,rfl⟩ := m.pull h.binary
  rw [reduced_ren h.binary (d.binary h.binary)] at r
  rw [wins_ren h.binary,k O u r l]

lemma couple_check (b : B.Binary) (n : x ≠ y) (l : B.leaves = {x,y}) (f : Bool → List Pair)
    (p : ∀ left : Bool, B.live (f left) ∧
      ∀ T ∈ B.localTrees, ∀ s : Bool, Fits c s x y T left → B.serves T (f left) s)
    (q : T ∈ B.localTrees) (hx : x ∈ T.leaves) (hy : y ∈ T.leaves)
    (t : ∀ S ∈ B.game, B.serves T S true → c = true → (B.run S).root = x) :
    Couple B x y c := by
  have d := (localTrees_iff b).mp q
  refine ⟨b,n,l,?_,⟨_,d,hx,hy,?_⟩⟩
  · intro a
    refine ⟨_,(live_iff b).mp (p a).1,?_⟩
    intro M m s fit
    exact (serves_iff b (m.binary b) _ _).mp
      ((p a).2 M ((localTrees_iff b).mpr m) s fit)
  intro S m r h
  rw [wins,← run_eq b]
  exact t S ((game_iff b).mpr m) ((serves_iff b (d.binary b) _ _).mpr r) h

lemma F_couple : Couple F 1 2 false :=
  couple_check (T := F) F_binary (by decide) F_labels
    (fun z => if z then [(2,1)] else [(1,2)]) (by decide +kernel)
    ((localTrees_iff F_binary).mpr (instance_of_check (M := F) F_binary (by decide +kernel)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma C_couple : Couple C 3 4 true := by
  have t := instance_of_check (M := fork 0 3 4) C_binary (by decide +kernel)
  exact couple_check C_binary (by decide) C_labels
    (fun z => if z then [(4,3),(4,3)] else [(4,3),(3,4)]) (by decide +kernel)
    ((localTrees_iff C_binary).mpr t) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma Couple.x_in (h : Couple B x y c) : x ∈ B.leaves := by simp [h.ports]
lemma Couple.y_in (h : Couple B x y c) : y ∈ B.leaves := by simp [h.ports]

lemma Couple.occupied (h : Couple B x y c) (d : B.TreeDisplay T) : x ∈ T.leaves ∨ y ∈ T.leaves := by
  obtain ⟨u,t⟩ := (d.binary h.binary).clean.leaves
  have l := d.leaves t
  rw [h.ports,mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · exact Or.inl t
  exact Or.inr t

end
end BlockCover
