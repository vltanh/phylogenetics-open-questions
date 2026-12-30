module

public import ComparableLadder.LadderJoin

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N : Net} {a b c d x y z p q r t u v w : ℕ} {S T : Set ℕ}


lemma ladder.impossible {g : ℕ} {W U : Finset ℕ}
    (hn : N.normal) (h : Screen N.X N.displays a b W U)
    (hl : N.ladder b p r) (e : N.pair g p d) (nd : ¬ N.retic d) : False := by
  obtain ⟨q,eq,hpq⟩ := hl.retic.other p
  have nqp := hn.incomparable eq hl.arc (Ne.symm hpq)
  have npq := hn.incomparable hl.arc eq hpq
  have nqb : ¬ N.reaches q b := by
    intro he
    rcases (hl.tree hn).split (S:=Set.univ) he with hu|hu
    · exact nqp hu
    · exact npq hu.reach
  have np : ¬ N.retic p := fun h' => hn.unstack hl.arc h' hl.retic
  obtain ⟨z,hz,hdz⟩ := hn.visible ((hn.rooted e.right).thenEdge e.right)
  have hgz := (tree.edge e.right nd).trans hdz
  have ndb := e.symm.left_excluded hn (hl.tree hn)
  have hzb : z ≠ b := by rintro rfl; exact ndb hdz.reach
  obtain ⟨u,_,nu,ep⟩ := hl.retic.side hn eq
  obtain ⟨m,hm,hqm,hrm⟩ := ep.left_leaf hn nu
  have hmb : m ≠ b := by rintro rfl; exact nqb hqm.reach
  have npm : ¬ N.reaches p m := by
    intro hpm
    rcases hqm.split (S:=Set.univ) hpm with hx|hx
    · exact npq hx
    · exact nqp hx.reach
  have alt (hgq : N.reaches g q) : N.reaches d q := by
    have hg : g ≠ q := by rintro rfl; exact nqp (edge_path e.left)
    obtain ⟨i,f,h'⟩ := path.first hgq hg
    rcases e.only _ f with hi|hi
    · exact False.elim (npq (hi ▸ h'.reach))
    · exact hi ▸ h'.reach
  have pin (x : ℕ) (hx : x ∈ N.X) (hne : x ≠ b) (hbx : N.displays b x z) : N.reaches r x := by
    exact hl.contained hn h.right hx (under_branch hn (hl.tree hn) e.left np hgz hbx) hne
  have hno (x : ℕ) (hx : x ∈ W) : ¬ N.displays a x b :=
    (h.W1 x hx a h.left h.not_left h.ne).2
  have hra : N.reaches r a := by
    by_contra hna
    have haz : a = z := by
      by_contra he
      exact hna (pin a h.left h.ne (h.all z hz (Ne.symm he) hzb).rev)
    have hsub (c : ℕ) (hc : c ∈ W) : N.reaches r c := by
      have hbc := (h.W1 c hc a h.left h.not_left h.ne).1
      rw [haz] at hbc
      exact pin c (h.sub hc) (fun h' => h.not_right (h' ▸ hc)) hbc
    obtain ⟨c,hc⟩ := h.nonempty
    have hrc := hsub c hc
    have hgq : ¬ N.reaches g q := by
      intro h'
      have hda : N.reaches d a := haz.symm ▸ hdz.reach
      exact hno c hc (joint hn h.right hda (((alt h').thenEdge eq).trans hrc) ndb)
    have hqz : ¬ N.reaches q z := by
      intro h'
      rcases hgz.split (S:=Set.univ) h' with he|he
      · exact nqp (he.reach.thenEdge e.left)
      · exact hgq he.reach
    have hma : m ≠ a := fun he => hqz (he.trans haz ▸ hqm.reach)
    have hmw : m ∉ W := fun h' => hrm (hsub m h')
    have hcma : N.displays c m a := by
      rw [haz]
      exact joint hn hz ((edge_path eq).trans hrc) hqm.reach hqz
    have hbma := (h.W3 c hc m hm hmw hma hmb).mp hcma
    rw [haz] at hbma
    exact npm (under_branch hn (hl.tree hn) e.left np hgz hbma)
  have hzw : z ∈ W := by
    by_contra hnz
    obtain ⟨c,hc⟩ := h.nonempty
    have hrc := pin c (h.sub hc) (fun h' => h.not_right (h' ▸ hc)) (h.W1 c hc z hz hnz hzb).1
    exact hno c hc (joint hn h.right hra hrc (hl.outside hn))
  have hda : ¬ N.reaches d a :=
    fun he => hno z hzw (joint hn h.right he hdz.reach ndb)
  have hgq : ¬ N.reaches g q :=
    fun h' => hda (((alt h').thenEdge eq).trans hra)
  have hamb : N.displays a m b :=
    joint hn h.right ((edge_path eq).trans hra) hqm.reach nqb
  have hmw : m ∉ W := fun h' => hno m h' hamb
  have hma : m ≠ a := fun he => hrm (he.symm ▸ hra)
  refine (h.W5 z hzw ?_ m hm hmw hma hmb).2 hamb
  intro y hy hyw hya hyb
  exact hl.separate hn e nd eq hgq hra hda hdz h.left h.all hy hya
    (h.W1 z hzw y hy hyw hyb).1

end Net

open Net

/-- Maximal ascent from an initial side reticulation to the first tree sibling. -/
theorem ladder_ascent (N : Net) (hN : N.normal)
    (b p r : ℕ) (e : N.pair p b r) (hr : N.retic r) :
    ∃ g u v d, N.ladder b u v ∧ N.pair g u d ∧ ¬ N.retic d := by
  exact ladder.ascend hN (.bottom e hr)

/-- A root path to the excluded vertex can be rerouted above the side reticulations.
The cluster still reaches a and includes the head g of the path to b. -/
theorem ladder_reroute (N : Net) (hN : N.normal) (a b p r g d q t : ℕ)
    (hl : N.ladder b p r) (e : N.pair g p d) (eq : N.edge q r)
    (hgq : ¬ N.reaches g q) (hdt : ¬ N.reaches d t) (hgt : ¬ N.tree g t)
    (h : N.displays a b t) :
    ∃ v : ℕ, ∃ T : Set ℕ, N.path T N.root t ∧ N.path Tᶜ v a ∧ N.path Tᶜ v g := by
  exact hl.reroute hN e eq hgq hdt hgt h

/-- The path transfer needed for condition W5. -/
theorem ladder_separation (N : Net) (hN : N.normal) (a b p r g d q z y : ℕ)
    (hl : N.ladder b p r) (e : N.pair g p d) (nd : ¬ N.retic d)
    (eq : N.edge q r) (hgq : ¬ N.reaches g q)
    (hra : N.reaches r a) (hda : ¬ N.reaches d a) (hdz : N.tree d z)
    (ha : a ∈ N.X) (hall : ∀ x ∈ N.X, x ≠ a → x ≠ b → N.displays a b x)
    (hyx : y ∈ N.X) (hya : y ≠ a) (hy : N.displays b z y) :
    N.displays a z y := by
  exact hl.separate hN e nd eq hgq hra hda hdz ha hall hyx hya hy

/-- Francis and Semple candidate recognition with comparable near siblings.
The all-third-leaf test forces the parent of b to be a reticulation. -/
theorem screened_parent (N : Net) (hN : N.normal) (a b : ℕ) (W : Finset ℕ)
    {U : Finset ℕ} (h : Screen N.X N.displays a b W U) (p : ℕ) (hp : N.edge p b) : N.retic p := by
  by_contra he
  obtain ⟨v,e⟩ := hN.binary hp he
  have hv : N.retic v := by
    by_contra hv
    obtain ⟨z,hz,hpz,hnz⟩ := e.symm.left_leaf hN hv
    have hpin (i : ℕ) (hi : i ≠ b) (hw : N.displays b i z) : False := by
      have hbi := under_branch hN tree.refl hp (hN.noLeafRetic _ h.right) hpz hw
      exact hi (hbi.leaf hN h.right).symm
    have heq : z = a := by
      by_contra hza
      have hzb : z ≠ b := by rintro rfl; exact hnz (reaches.refl _ _)
      exact hpin a h.ne (h.all z hz hza hzb).rev
    obtain ⟨c,hc⟩ := h.nonempty
    refine hpin c (fun h' => h.not_right (h' ▸ hc)) ?_
    rw [heq]
    exact (h.W1 c hc a h.left h.not_left h.ne).1
  obtain ⟨g,u,r,d,hl,eg,nd⟩ := ladder.ascend hN (.bottom e hv)
  exact hl.impossible hN h eg nd

theorem parent_is_retic (N : Net) (hN : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Candidate N.X N.displays a b W) (p : ℕ) (hp : N.edge p b) : N.retic p := by
  exact screened_parent N hN a b W h p hp

end ComparableLadder
