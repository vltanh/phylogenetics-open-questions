module

public import TripletHardness.Ports

@[expose] public section

namespace TripletHardness
open Taxon

lemma before_symm {ι : Type} {N : GallCode ι} {d : Fin N.height} {x y : ι}
    (h : Before N d x y) : Before N d y x := fun e he => (h e he).symm

lemma before_trans {ι : Type} {N : GallCode ι} {d : Fin N.height} {x y z : ι}
    (h : Before N d x y) (h' : Before N d y z) : Before N d x z :=
  fun e he => (h e he).trans (h' e he)

/-- A displayed triplet is read at any already-known separating node. -/
lemma displays_at_split {ι : Type} (N : GallCode ι) (d : Fin N.height) (x y z : ι)
    (hxy : Before N d x y) (hxz : Before N d x z)
    (hs : ¬(N.address x d = N.address y d ∧ N.address x d = N.address z d)) :
    Displays N x y z ↔ portTriplet (N.address x d) (N.address y d) (N.address z d) := by
  constructor
  · rintro ⟨e,hexy,hexz,hp⟩
    rcases lt_trichotomy e d with hed | hed | hde
    · have hab := hxy e hed
      have hac := hxz e hed
      rw [← hab, ← hac] at hp
      exact False.elim (port_not_constant _ hp)
    · subst e
      exact hp
    · exact False.elim (hs ⟨hexy d hde, hexz d hde⟩)
  · intro hp
    exact ⟨d,hxy,hxz,hp⟩

lemma displays_compatible {ι : Type} {N : GallCode ι} {d : Fin N.height} {x y z : ι}
    (hxy : Before N d x y) (hxz : Before N d x z) (h : Displays N x y z) :
    portCompatible (N.address x d) (N.address y d) (N.address z d) := by
  classical
  by_cases hs : N.address x d = N.address y d ∧ N.address x d = N.address z d
  · exact Or.inl hs
  · exact Or.inr ((displays_at_split N d x y z hxy hxz hs).1 h)

/-- The actual supporting gall and anchor positions, derived from address semantics. -/
theorem scaffold_gall {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ d : Fin N.height, ∃ s t : Bool, ∃ i j k : ℕ,
      Before N d a b ∧ Before N d a c ∧ Before N d a z ∧ s ≠ t ∧ i < j ∧
      N.address a d = some (s,i) ∧ N.address b d = some (s,j) ∧
      N.address c d = some (t,k) ∧ N.address z d = none := by
  classical
  rcases h with ⟨h2,h4,h3,h7⟩
  let D : Finset (Fin N.height) := Finset.univ.filter (fun d =>
    ¬(N.address a d = N.address b d ∧ N.address a d = N.address c d ∧
      N.address a d = N.address z d))
  have hD : D.Nonempty := by
    rcases h2 with ⟨e,_,_,hp⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
    intro he
    exact port_ne_first hp he.2.2
  let d := D.min' hD
  have hd : d ∈ D := Finset.min'_mem D hD
  have hdnot : ¬(N.address a d = N.address b d ∧ N.address a d = N.address c d ∧
      N.address a d = N.address z d) := (Finset.mem_filter.mp hd).2
  have prev : ∀ e : Fin N.height, e < d →
      N.address a e = N.address b e ∧ N.address a e = N.address c e ∧
      N.address a e = N.address z e := by
    intro e he
    by_contra hn
    have hem : e ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hn⟩
    have hde : d ≤ e := Finset.min'_le D e hem
    exact (not_lt_of_ge hde) he
  have hab : Before N d a b := fun e he => (prev e he).1
  have hac : Before N d a c := fun e he => (prev e he).2.1
  have haz : Before N d a z := fun e he => (prev e he).2.2
  have hba := before_symm hab
  have hca := before_symm hac
  have hza := before_symm haz
  have hbz := before_trans hba haz
  have hbc := before_trans hba hac
  have hcz := before_trans hca haz
  have hcb := before_trans hca hab
  have p2 := displays_compatible hab haz h2
  have p3 := displays_compatible hbz hba h3
  have p4 := displays_compatible haz hac h4
  have p7 := displays_compatible hcz hcb h7
  rcases four_scaffold_completion p2 p4 p3 p7 with ⟨p1,p5,p6⟩
  rcases scaffold_ports p1 p2 p3 p4 p5 p6 p7 hdnot with
    ⟨s,t,i,j,k,hst,hij,ha,hb,hc,hz⟩
  exact ⟨d,s,t,i,j,k,hab,hac,haz,hst,hij,ha,hb,hc,hz⟩

/-- A guard prevents a leaf from separating above the supporting gall. -/
lemma guard_before {α : Type} {N : GallCode (Taxon α)} {d : Fin N.height} {v : α}
    (hab : Before N d a b) (h : Displays N (var v) b a) : Before N d (var v) a := by
  rcases h with ⟨e,hvb,hva,hp⟩
  have hde : d ≤ e := by
    by_contra hn
    have hed : e < d := lt_of_not_ge hn
    exact (port_ne_second hp) (hab e hed).symm
  intro f hfd
  exact hva f (lt_of_lt_of_le hfd hde)

/-- New forcing lemma: the two concrete guards select exactly one open side. -/
theorem guarded_position {α : Type} {N : GallCode (Taxon α)} {d : Fin N.height}
    {s : Bool} {i j : ℕ} (hab : Before N d a b) (haz : Before N d a z)
    (ha : N.address a d = some (s,i)) (hb : N.address b d = some (s,j))
    (hz : N.address z d = none) (hij : i < j) {v : α} (hv : Good N v) :
    Before N d (var v) a ∧
      ∃ k : ℕ, N.address (var v) d = some (s,k) ∧ i < k ∧ k < j := by
  have hva : Before N d (var v) a := guard_before hab hv.1
  have hvb := before_trans hva hab
  have hbz := before_trans (before_symm hab) haz
  have hbv := before_trans (before_symm hab) (before_symm hva)
  have split1 : ¬(N.address (var v) d = N.address b d ∧
      N.address (var v) d = N.address a d) := by
    intro h
    have e : N.address a d = N.address b d := h.2.symm.trans h.1
    rw [ha,hb] at e
    have : i = j := congrArg Prod.snd (Option.some.inj e)
    omega
  have split2 : ¬(N.address b d = N.address z d ∧
      N.address b d = N.address (var v) d) := by simp [hb,hz]
  have p1 := (displays_at_split N d (var v) b a hvb hva split1).1 hv.1
  have p2 := (displays_at_split N d b z (var v) hbz hbv split2).1 hv.2
  rw [ha,hb] at p1
  rw [hb,hz] at p2
  exact ⟨hva, (two_guard_interval s i j hij _).1 ⟨p1,p2⟩⟩

/-- Every data triplet whose two variables pass their guards respects one rank. -/
theorem guarded_data_order {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ r : α → ℕ, ∀ u v : α, Good N u → Good N v →
      Displays N z (var v) (var u) → r u < r v := by
  rcases scaffold_gall N h with
    ⟨d,s,t,i,j,k,hab,hac,haz,hst,hij,ha,hb,hc,hz⟩
  let r : α → ℕ := fun v => match N.address (var v) d with
    | none => 0
    | some (_,q) => q
  refine ⟨r, ?_⟩
  intro u v hu hv hdata
  rcases guarded_position hab haz ha hb hz hij hu with ⟨hua,iu,hpu,hui,huj⟩
  rcases guarded_position hab haz ha hb hz hij hv with ⟨hva,iv,hpv,hvi,hvj⟩
  have hzv := before_trans (before_symm haz) (before_symm hva)
  have hzu := before_trans (before_symm haz) (before_symm hua)
  have hs : ¬(N.address z d = N.address (var v) d ∧
      N.address z d = N.address (var u) d) := by simp [hz,hpv]
  have hp := (displays_at_split N d z (var v) (var u) hzv hzu hs).1 hdata
  rw [hz,hpv,hpu] at hp
  have hi : iu < iv := (bottom_order s iu iv).1 hp
  simpa [r,hpu,hpv] using hi

end TripletHardness
