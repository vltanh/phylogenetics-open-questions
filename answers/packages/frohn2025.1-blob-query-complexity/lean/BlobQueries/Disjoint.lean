module

public import BlobQueries.Joined
public import BlobQueries.Double

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V} {σ : Switch N}

variable {A B : Finset α} {P' Q' : Finset V}

def Arm (N : Model α V) (A : Finset α) (x : V) (P : Finset V) :=
  ∃ u a, a ∈ A ∧ Walk N.toDAG u (N.taxon a) P ∧ N.rank u ≤ N.rank x

theorem Arm.tail (hp : Arm N A x P) (hx : x ∈ P) :
    ∃ p ⊆ P, Joined N p x ∧ (∃ a ∈ A, N.taxon a ∈ p) ∧
      ∀ z ∈ p, z ≠ x → N.rank x < N.rank z := by
  obtain ⟨_, a, ha, h, _⟩ := hp
  obtain ⟨_, p, _, q, _, hsub⟩ := h.split hx
  exact ⟨p, hsub, fun _ hz hn => q.previous hz hn, ⟨a, ha, q.dst⟩,
    fun _ hz hn => q.after hz hn.symm⟩

theorem Arm.extend (hp : Arm N A x P) (hx : x ∉ P) :
    ∃ p, Joined N p N.root ∧ (∃ a ∈ A, N.taxon a ∈ p) ∧
      ∀ z ∈ p, z ∉ P → N.rank z ≤ N.rank x ∧ z ≠ x := by
  obtain ⟨u, a, ha, h, hle⟩ := hp
  obtain ⟨R, r⟩ := N.root_reaches u
  have hh := r.append h
  refine ⟨R ∪ P, fun _ hz hn => hh.previous hz hn, ⟨a, ha, hh.dst⟩, ?_⟩
  intro z hz hn
  have hzr := (mem_union.mp hz).resolve_right hn
  have hrz := (r.ranks hzr).2.1
  refine ⟨hrz.trans hle, fun e => ?_⟩
  subst z
  have he := (r.ranks hzr).2.2.2 (le_antisymm hrz hle)
  exact hx (he.symm ▸ h.src)

theorem Joined.union (hp : Joined N P u) (hq : Joined N Q u) : Joined N (P ∪ Q) u := by
  intro z hz hn
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨y, hy, e⟩ := hp z hz hn
    exact ⟨_, mem_union_left _ hy, e⟩
  obtain ⟨y, hy, e⟩ := hq z hz hn
  exact ⟨_, mem_union_right _ hy, e⟩

theorem splice (hsep : Separated N A B)
    (hp : Arm N A x P) (hp' : Arm N A x P') (hq : Arm N B x Q) (hq' : Arm N B x Q')
    (hdp : Disjoint P P') (hdq : Disjoint Q Q')
    (hxp : x ∈ P) (hxq : x ∈ Q)
    (hmax : ∀ z, z ∈ P ∪ P' → z ∈ Q ∪ Q' → N.rank z ≤ N.rank x) :
    False := by
  have hxp' := disjoint_left.mp hdp hxp
  have hxq' := disjoint_left.mp hdq hxq
  obtain ⟨p, subp, jp, mp, highp⟩ := hp.tail hxp
  obtain ⟨q, subq, jq, mq, highq⟩ := hq.tail hxq
  obtain ⟨p', jp', mp', lowp⟩ := hp'.extend hxp'
  obtain ⟨q', jq', mq', lowq⟩ := hq'.extend hxq'
  refine Mixed.meet
    (show Mixed N A B (p ∪ q) from
      ⟨mp.imp fun _ h => ⟨h.1, mem_union_left _ h.2⟩,
       mq.imp fun _ h => ⟨h.1, mem_union_right _ h.2⟩⟩)
    (show Mixed N A B (p' ∪ q') from
      ⟨mp'.imp fun _ h => ⟨h.1, mem_union_left _ h.2⟩,
       mq'.imp fun _ h => ⟨h.1, mem_union_right _ h.2⟩⟩)
    (jp.union jq) (jp'.union jq') hsep (disjoint_left.mpr ?_)
  intro z hz hz'
  have ht (hn : z ≠ x) : N.rank x < N.rank z :=
    (mem_union.mp hz).elim (fun h => highp _ h hn) (fun h => highq _ h hn)
  have hne : z ≠ x := by
    intro e
    subst z
    rcases mem_union.mp hz' with h | h
    · exact (lowp _ h hxp').2 rfl
    exact (lowq _ h hxq').2 rfl
  have nh := Nat.not_le_of_lt (ht hne)
  rcases mem_union.mp hz' with h | h
  · have hzp : z ∈ P' := by by_contra hn; exact nh (lowp _ h hn).1
    have hzq := (mem_union.mp hz).resolve_left fun h => disjoint_left.mp hdp (subp h) hzp
    exact nh (hmax z (mem_union_right _ hzp) (mem_union_left _ (subq hzq)))
  have hzq : z ∈ Q' := by by_contra hn; exact nh (lowq _ h hn).1
  have hzp := (mem_union.mp hz).resolve_right fun h => disjoint_left.mp hdq (subq h) hzq
  exact nh (hmax z (mem_union_left _ (subp hzp)) (mem_union_right _ hzq))

/-- `lem:splice` Separation in every switching rules out treks disjoint on corresponding arms. -/
theorem arms_meet {a b c d : α} (hsep : Separated N A B)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    (p : Walk N.toDAG u (N.taxon a) P) (q : Walk N.toDAG u (N.taxon b) Q)
    (p' : Walk N.toDAG v (N.taxon c) P') (q' : Walk N.toDAG v (N.taxon d) Q')
    (hdp : Disjoint P P') (hdq : Disjoint Q Q') : False := by
  let L := P ∪ P'
  let R := Q ∪ Q'
  have hu : u ∈ L ∩ R := mem_inter.mpr ⟨mem_union_left _ p.src, mem_union_left _ q.src⟩
  have hv : v ∈ L ∩ R := mem_inter.mpr ⟨mem_union_right _ p'.src, mem_union_right _ q'.src⟩
  obtain ⟨x, hx, hm⟩ := exists_max_image (L ∩ R) N.rank ⟨u, hu⟩
  have hp : Arm N A x P := ⟨u, a, ha, p, hm _ hu⟩
  have hq : Arm N B x Q := ⟨u, b, hb, q, hm _ hu⟩
  have hp' : Arm N A x P' := ⟨v, c, hc, p', hm _ hv⟩
  have hq' : Arm N B x Q' := ⟨v, d, hd, q', hm _ hv⟩
  have max (z) (hz : z ∈ P ∪ P') (hz' : z ∈ Q ∪ Q') := hm z (mem_inter.mpr ⟨hz, hz'⟩)
  obtain ⟨hl, hr⟩ := mem_inter.mp hx
  rcases mem_union.mp hl with hl | hl <;> rcases mem_union.mp hr with hr | hr
  · exact splice hsep hp hp' hq hq' hdp hdq hl hr max
  · exact splice hsep hp hp' hq' hq hdp hdq.symm hl hr (by rw [union_comm Q']; exact max)
  · exact splice hsep hp' hp hq hq' hdp.symm hdq hl hr (by rw [union_comm P']; exact max)
  · exact splice hsep hp' hp hq' hq hdp.symm hdq.symm hl hr
      (by rw [union_comm P', union_comm Q']; exact max)

variable [Fintype V]

theorem Separated.controls (hsep : Separated N A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    (∃ v, Controls N A B v) ∨ ∃ v, Controls N B A v := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine controls_of_barrier (barrier_of_meet ⟨_, b, hb, rfl⟩ ?_ ?_)
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨_, pa⟩ := N.root_reaches (N.taxon a)
    obtain ⟨_, pd⟩ := N.root_reaches (N.taxon d)
    exact ⟨_, _, ⟨a, ha, rfl⟩, pa.through pd⟩
  · rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩ R S
      ⟨_, ⟨a₁, ha₁, rfl⟩, p⟩ ⟨_, ⟨a₂, ha₂, rfl⟩, q⟩ hd
    obtain ⟨u, P, Q, p₁, q₁, hp, hq⟩ := unpack p
    obtain ⟨v, P', Q', p₂, q₂, hp', hq'⟩ := unpack q
    exact arms_meet hsep ha₁ hb₁ ha₂ hb₂ p₁ q₁ p₂ q₂
      (disjoint_left.mpr fun z hz hz' => disjoint_left.mp hd (hp z hz) (hp' z hz'))
      (disjoint_left.mpr fun z hz hz' => disjoint_left.mp hd (hq z hz) (hq' z hz'))

/-- `lem:control` Common switching splits force a vertex on one side of every trek. -/
theorem common_controls [DecidableEq α] {Y : Finset α} (h : N.Common Y A) :
    (∃ v, Controls N A (Y \ A) v) ∨ ∃ v, Controls N (Y \ A) A v := by
  obtain ⟨hsub, ha, hb, h⟩ := h
  refine Separated.controls ?_ ha hb
  intro τ
  obtain ⟨v, hv | hv⟩ := h τ
  · refine ⟨v, fun a h₁ b h₂ he => ?_⟩
    obtain ⟨hy, hn⟩ := mem_sdiff.mp h₂
    exact hn ((hv _ hy).mp (he.mp ((hv _ (hsub h₁)).mpr h₁)))
  refine ⟨v, fun a h₁ b h₂ he => ?_⟩
  obtain ⟨hy, hn⟩ := mem_sdiff.mp h₂
  exact ((hv _ (hsub h₁)).mp (he.mpr ((hv _ hy).mpr hn))) h₁

end BlobQueries.Network
