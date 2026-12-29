module

public import MasnHardness.Locked
public import MasnHardness.Region

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

namespace LiteralCase
open Arm

variable {q : ℕ} {W : Switch q} {i j k : Slot q} {r s : Layer q}
  {x y z : Arm q} {A B H : Finset (Slot q)} {S : Finset (Arm q)}
  {K : Finset (Option (Slot q))}

abbrev Clean (W : Switch q) := ∀ i, ¬ Linked W i i

variable {T : Network ℕ (Option (Slot q))}

lemma small_agreement (L : Literal (frameNet univ) (tower W) T K) :
    T.vertices.card ≤ depth q := by
  obtain ⟨D,a,R,m,inj,_,_⟩ := L.2.2.2.1
  rw [← card_image_iff.mpr inj]
  apply le_trans _ (frame_size univ)
  apply card_le_card
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact (live_iff.mp (a.1.live (m v hv))).1

lemma climbs {X α : Type} [DecidableEq X] {T : Network X α}
    (v : X → ℕ) (e : ∀ x y, Edge T x y → v y ≤ v x + 1)
    (x : X) (m : x ∈ T.vertices) :
    v x ≤ v T.root + T.vertices.card := by
  have p : ∀ {u}, Reach T T.root u →
      v u + (Desc T u).card ≤ v T.root + T.vertices.card := by
    intro u g
    induction g with
    | refl => exact Nat.add_le_add_left (card_filter_le _ _) _
    | tail _ k ih =>
      have := desc_lt k
      have := e _ _ k
      omega
  exact (Nat.le_add_right _ _).trans (p (T.rooted _ m))

def options (G : Finset (Option (Slot q))) : Finset (Slot q) :=
  univ.filter fun i => some i ∈ G

lemma option_mem {G : Finset (Option (Slot q))} : i ∈ options G ↔ some i ∈ G := by
  simp [options]

lemma some_card (G : Finset (Option (Slot q))) : G.card ≤ (options G).card + 1 := by
  rw [← chosen_size]
  apply card_le_card
  intro x h
  cases x with
  | none => exact chosen_end _
  | some i => exact chosen_mem.mpr (option_mem.mpr h)

lemma literal_free (W : Switch q) (c : Clean W)
    (L : Literal (frameNet univ) (tower W) T K) : Free W (options (Labels T)) := by
  have size := small_agreement L
  obtain ⟨D,p,f,_,_,lab,edge⟩ := L.2.2.2.2
  have forced : ∀ i ∈ options (Labels T), ∀ j ∈ options (Labels T), Linked W i j →
      0 < distance i (f T.root) := by
    intro i hi j hj g
    have m := option_mem.mp hi
    have k := option_mem.mp hj
    have a := L.2.2.1 m
    have b := L.2.2.1 k
    obtain ⟨u,h⟩ := labels_iff.mp m
    have z : f u = tip i := sign_unique (lab _ _ h) rfl
    have bound := climbs (T:=T) (fun x => distance i (f x))
      (fun x y e => slow p.1 a b g (edge x y e)) u (lab_mem h)
    rw [z,show distance i (tip i) = depth q + 2 from by simp [distance,Locked,level]] at bound
    omega
  intro i hi j hj g
  have eq := exclusive (forced _ hi _ hj g) (forced _ hj _ hi (W.symmetric _ _ g))
  subst j
  exact c i g

lemma literal_upper (W : Switch q) (c : Clean W) :
    StrictOpt (frameNet univ) (tower W) ≤ optimum W + 1 := by
  unfold StrictOpt
  apply Finset.sup_le
  intro g m
  obtain ⟨_,T,rfl,K,L⟩ := mem_filter.mp m
  refine (some_card _).trans (Nat.add_le_add_right ?_ _)
  unfold optimum
  exact le_sup (f:=Finset.card) (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),literal_free W c L⟩)

end LiteralCase

end
end MasnHardnessChallenge
