module

public import ComparableLadder.Fork

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

namespace Side
variable (D : N.Side b r p q d l)
include D

theorem track (H : N.normal) : N.tree p l :=
  (tree.edge D.branch.left (H.child D.branch D.isRetic)).trans D.witness

theorem away (H : N.normal) : ¬ N.reaches q l := by
  intro h
  rcases (D.track H).split h with hq|hq
  · exact H.incomparable D.right D.left D.ne.symm hq
  exact H.incomparable D.left D.right D.ne hq.reach

theorem neq (H : N.normal) : l ≠ b := by
  intro he
  exact D.away H (he.symm ▸ (edge_path D.right).thenEdge D.edge)

theorem force_label (H : N.normal)
    (hx : ∀ x ∈ N.zone p, x = l) : d = l := by
  by_contra he
  obtain ⟨u,hu,ht⟩ := path.first D.witness.reach he
  obtain ⟨v,G⟩ := H.binary hu (H.child D.branch D.isRetic)
  obtain ⟨x,hx₁,hx₂⟩ := H.visible ((H.rooted G.right).thenEdge G.right)
  obtain ⟨y,hy₁,hy₂⟩ := H.visible ((H.rooted G.left).thenEdge G.left)
  have hf := tree.edge D.branch.left (H.child D.branch D.isRetic)
  have tv := tree.edge G.right (D.toFork.no_lower H D.branch G.right)
  have tu := tree.edge G.left (D.toFork.no_lower H D.branch G.left)
  have hex := hx x (Finset.mem_filter.mpr ⟨hx₁,dominates H (hf.trans (tv.trans hx₂))⟩)
  have hey := hx y (Finset.mem_filter.mpr ⟨hy₁,dominates H (hf.trans (tu.trans hy₂))⟩)
  exact avoid_sibling H G (D.toFork.no_lower H D.branch G.left)
    (D.toFork.no_lower H D.branch G.right) hx₂ ((hey.trans hex.symm) ▸ hy₂.reach)

theorem cannot (H : N.normal) (hp : p ∉ S) (hl : N.path S w l)
    (hb : N.path S w b) : False := by
  have h := enter_branch D.branch.left (H.child D.branch D.isRetic) D.witness hl hp
  have hq := (D.toFork.back H hb hl D.member (D.neq H)).resolve_left fun g => hp g.last
  exact H.incomparable D.left D.right D.ne (((edge_path D.branch.left).trans h).trans hq.reach)

theorem together (H : N.normal) (hx : N.visible p x) : ¬ N.displays b l x := by
  rintro ⟨w,S,hy,hb,hl⟩
  exact D.cannot H (show p ∉ Sᶜ from fun h => h (hx S hy)) hl hb

theorem common (H : N.normal) (e : N.edge u p) (e' : N.edge u q)
    (hx : x ∈ N.X) (hn : x ≠ b) (h : N.displays b x l) :
    x ∈ N.region p b ∨ x ∈ N.region q b := by
  obtain ⟨w,S,hl,hb,hy⟩ := h
  have hp := not_parent H D.isRetic D.left
  have hq := not_parent H D.isRetic D.right
  have hu := dominates H ((tree.edge e hp).trans (D.track H)) _ hl
  rcases D.toFork.back H hb hy hx hn with h₁|h₁
  · have hw := enter_branch e hp .refl h₁ (fun h => h hu)
    exact Or.inl (Finset.mem_filter.mpr ⟨hx,hw.trans hy.reach,hn⟩)
  have hw := enter_branch e' hq .refl h₁ (fun h => h hu)
  exact Or.inr (Finset.mem_filter.mpr ⟨hx,hw.trans hy.reach,hn⟩)

theorem apart (H : N.normal) (e : N.edge u p) (h : ¬ N.reaches u q) :
    ∃ m ∈ N.X, m ≠ b ∧ m ≠ l ∧ ¬ N.displays b m l ∧ N.displays b l m ∧
      ∀ y ∈ N.X, y ≠ b → N.displays y l m → y ∈ N.region p b := by
  have hp := not_parent H D.isRetic D.left
  obtain ⟨v,F⟩ := H.binary e (H.separated e D.left D.isRetic)
  have hv : ¬ N.retic v := fun h₁ => h (D.toFork.upper H F h₁)
  obtain ⟨m,hm,t⟩ := H.visible ((H.rooted F.right).thenEdge F.right)
  have hx := avoid_sibling H F hp hv t
  have he : m ≠ b := fun e => hx (e.symm ▸ (edge_path D.left).thenEdge D.edge)
  have he' : m ≠ l := fun e => hx (e.symm ▸ (D.track H).reach)
  have tm := (tree.edge F.right hv).trans t
  refine ⟨m,hm,he,he',?_,joint H hm ((edge_path D.left).thenEdge D.edge) (D.track H).reach hx,?_⟩
  · rintro ⟨w,S,hl,hb,hy⟩
    have hu := dominates H ((tree.edge e hp).trans (D.track H)) _ hl
    have hw := enter_branch F.right hv t hy (fun h => h hu)
    rcases D.toFork.back H hb hy hm he with h₁|h₁
    · exact avoid_sibling H ⟨F.right,F.left,F.ne.symm,fun x h => (F.only x h).symm⟩ hv hp .refl
        (hw.trans h₁.reach)
    exact h (((edge_path F.right).trans hw).trans h₁.reach)
  · rintro y hy hn ⟨w,S,h₁,h₂,h₃⟩
    have hu := dominates H tm _ h₁
    have hw := enter_branch e hp (D.track H) h₃ (fun h => h hu)
    exact Finset.mem_filter.mpr ⟨hy,hw.trans h₂.reach,hn⟩

end Side

theorem Fork.side (H : N.normal) (F : N.Fork b r p q) :
    ∃ d l, N.Side b r p q d l := by
  obtain ⟨d,h⟩ := H.binary F.left (not_parent H F.isRetic F.left)
  obtain ⟨l,hl,ht⟩ := H.visible ((H.rooted h.right).thenEdge h.right)
  exact ⟨d,l,F,⟨h.right,h.left,h.ne.symm,fun i hi => (h.only i hi).symm⟩,hl,ht⟩

theorem Fork.above (H : N.normal) (F : N.Fork b r p q) : ∃ u, N.edge u p := by
  apply rooted_parent (H.rooted F.left)
  intro he
  exact H.incomparable F.left F.right F.ne (he ▸ H.rooted F.right)

theorem pair_placement (H : N.normal) (F : N.Fork b r p q)
    (e : N.edge u p) (e' : N.edge v q) :
    u = v ∨ ¬ N.reaches u q ∨ ¬ N.reaches v p := by
  by_cases he : u = v
  · exact .inl he
  right
  by_contra! h
  have hu : u ≠ q := fun hu =>
    H.incomparable F.right F.left F.ne.symm (hu ▸ edge_path e)
  have hv : v ≠ p := fun hv =>
    H.incomparable F.left F.right F.ne (hv ▸ edge_path e')
  obtain ⟨z,hz,hvq⟩ := path.back h.1 hu
  obtain ⟨w,hw,hup⟩ := path.back h.2 hv
  have hv' : N.reaches u v := (parent_eq (not_parent H F.isRetic F.right) hvq e') ▸ hz
  have hu' : N.reaches v u := (parent_eq (not_parent H F.isRetic F.left) hup e) ▸ hw
  exact he (hv'.antisymm H hu')

end Net
end ComparableLadder
