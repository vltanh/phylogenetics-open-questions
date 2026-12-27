module
public import StackOrientation.Basic
@[expose] public noncomputable section
namespace StackOrientation
open Finset

variable {G H : Graph} {r : ℕ} {e : Arc} {A : Finset Arc}

def flux (A : Finset Arc) (a : Arc) : ℕ :=
  1 + if (parents A a.1).card = 2 then 1 else 0

def toll (H : Graph) (A : Finset Arc) (a : Arc) : ℕ :=
  (if (parents A a.1).card = 2 ∧ a.2 ∈ leaves H then 1 else 0) +
  (if (parents A a.1).card = 2 ∧ (parents A a.2).card = 2 then 1 else 0)

theorem budget (s : Simple H) (ha : oriented H r A) (v) (hv : v ∈ H.vertices)
    (deg : if v = r then (adj H v).card = 2 else (adj H v).card = 1 ∨ (adj H v).card = 3) :
    (∑ a ∈ A with a.2 = v, flux A a) ≤ (∑ a ∈ A with a.1 = v, flux A a) +
      (if v ∈ leaves H then 1 else 0) + ∑ a ∈ A with a.2 = v, toll H A a := by
  let I := A.filter fun a => a.2 = v
  let O := A.filter fun a => a.1 = v
  let p := fun a : Arc => (parents A a.1).card = 2
  let b := (I.filter p).card
  have pc : (parents A v).card = I.card := par_card A v
  have sub : b ≤ I.card := card_filter_le ..
  have eq : (∑ a ∈ I, flux A a) = I.card + b := by
    simp [flux,sum_add_distrib,b,p]
  have out : (∑ a ∈ O, flux A a) = O.card * (1 + if I.card = 2 then 1 else 0) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun a h => ?_
    rw [flux,show a.1 = v from (mem_filter.mp h).2,pc]
  have spent : (∑ a ∈ I, toll H A a) =
      (if v ∈ leaves H then b else 0) + if I.card = 2 then b else 0 := by
    have step (a) (h : a ∈ I) : toll H A a =
        (if v ∈ leaves H then (if p a then 1 else 0) else 0) +
        (if I.card = 2 then (if p a then 1 else 0) else 0) := by
      rw [toll,show a.2 = v from (mem_filter.mp h).2,pc]
      unfold p
      split_ifs <;> grind
    rw [sum_congr rfl step,sum_add_distrib]
    split_ifs <;> simp [b]
  have d : I.card + O.card = (adj H v).card := by rw [←pc]; exact arc_degrees s ha v
  have legal := ha.2.2.1 v hv
  have leaf : v ∈ leaves H ↔ (adj H v).card = 1 := by simp [leaves,hv]
  rw [allowed,pc] at legal
  rw [eq,out,spent]
  simp only [leaf] at legal ⊢
  split_ifs at legal deg ⊢ <;> omega

theorem collect_by (A : Finset Arc) (S : Finset ℕ) (p : Arc → ℕ) (f : Arc → ℕ) :
    (∑ v ∈ S, ∑ a ∈ A with p a = v, f a) =
      ∑ a ∈ A, if p a ∈ S then f a else 0 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

theorem prefix_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) {P : Finset ℕ} (hP : Ideal A P) :
    cut A P ≤ (leaves G).card + reticLeaves (split G e r) A + «stacks» A := by
  let H := split G e r
  let S := H.vertices \ P
  have simH := split_simple hG.1 he hr
  have h := sum_le_sum (s := S) fun v hv =>
    budget simH hA v (mem_sdiff.mp hv).1 (split_sizes hG he hr (mem_sdiff.mp hv).1)
  rw [sum_add_distrib,sum_add_distrib,collect_by A S Prod.snd,collect_by A S Prod.fst,
    collect_by A S Prod.snd] at h
  have step : cut A P + (∑ a ∈ A, if a.1 ∈ S then flux A a else 0) ≤
      ∑ a ∈ A, if a.2 ∈ S then flux A a else 0 := by
    rw [show cut A P = ∑ a ∈ A, if a.1 ∈ P ∧ a.2 ∉ P then 1 else 0 by simp [cut],←sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have endp := simH.endpoints (hA.1 _ ha)
    have cl := hP a ha
    simp only [S,H,mem_sdiff,endp.1,endp.2.1,true_and]
    have lo : 1 ≤ flux A a := Nat.le_add_right ..
    split_ifs <;> first | omega | tauto
  have lf : (∑ v ∈ S, if v ∈ leaves H then 1 else 0) ≤ (leaves G).card := by
    rw [show leaves H = _ from split_leaves hG.1 he hr,sum_boole]
    exact card_le_card fun x hx => (mem_filter.mp hx).2
  have ch : (∑ a ∈ A, if a.2 ∈ S then toll H A a else 0) ≤
      reticLeaves H A + «stacks» A := by
    calc
      _ ≤ ∑ a ∈ A, toll H A a := sum_le_sum fun a _ => by split <;> simp
      _ = _ := by simp [toll,sum_add_distrib,reticLeaves,«stacks»]
  change cut A P ≤ (leaves G).card + reticLeaves H A + «stacks» A
  unfold H at *
  omega

theorem retic_bound (s : Simple H) (ha : oriented H r A) : reticLeaves H A ≤ (leaves H).card := by
  let F := A.filter fun a => (parents A a.1).card = 2 ∧ a.2 ∈ leaves H
  have uniq (v) (hv : v ∈ leaves H) : (parents A v).card ≤ 1 := by
    have := arc_degrees s ha v
    rw [(mem_filter.mp hv).2] at this
    omega
  have inj : Set.InjOn Prod.snd (↑F : Set Arc) := by
    intro a ha b hb eq
    obtain ⟨h,_,hl⟩ := mem_filter.mp ha
    have step := card_le_one.mp (uniq _ hl)
    apply Prod.ext _ eq
    apply step _ (mem_par.mpr h) _
    rw [eq]
    exact mem_par.mpr (mem_filter.mp hb).1
  unfold reticLeaves
  rw [←card_image_of_injOn inj]
  apply card_le_card
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  exact (mem_filter.mp ha).2.2

end StackOrientation
