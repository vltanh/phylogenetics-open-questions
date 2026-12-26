module
public import Mathlib

@[expose] public section
namespace DepthMin

/-- One site can be plain or marked. Each higher level consists of an
unordered pair of patterns below the two interchangeable daughters. -/
def MarkedPattern : ℕ → Type
  | 0 => Bool
  | h+1 => Sym2 (MarkedPattern h)

noncomputable instance (h : ℕ) : Fintype (MarkedPattern h) := by
  classical
  induction h with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ h ih =>
    letI : Fintype (MarkedPattern h) := ih
    exact inferInstanceAs (Fintype (Sym2 (MarkedPattern h)))

def markWeight : (h : ℕ) → MarkedPattern h → ℕ
  | 0, b => b.toNat
  | h+1, ab => Sym2.lift ⟨fun x y => markWeight h x + markWeight h y,
      fun _ _ => Nat.add_comm _ _⟩ ab

theorem marks_at_root (h : ℕ) (left right : MarkedPattern h) :
    markWeight (h+1) (Sym2.mk left right) = markWeight h left + markWeight h right := by rfl

/-- Root pairs whose unordered daughter profiles are the requested pair. -/
def profilePair {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a b : β) : Finset (Sym2 α) :=
  trees.sym2.filter (fun children => children.map profile = Sym2.mk a b)

/-- An equal-profile root fiber consists of unordered pairs with repetition. -/
theorem equal_profile_root_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a : β) :
    (profilePair trees profile a a).card =
      ((trees.filter (fun t => profile t = a)).card+1).choose 2 := by
  have hf : profilePair trees profile a a = (trees.filter (fun t => profile t = a)).sym2 := by
    ext children
    induction children using Sym2.ind with
    | _ x y =>
      simp only [profilePair, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.map_mk, Sym2.eq_iff,
        or_self]
      tauto
  rw [hf, Finset.card_sym2]

/-- For distinct profiles the children are distinguished by their profiles. -/
theorem distinct_profile_root_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a b : β) (hab : a ≠ b) :
    (profilePair trees profile a b).card =
      (trees.filter (fun t => profile t = a)).card * (trees.filter (fun t => profile t = b)).card := by
  let left := trees.filter (fun t => profile t = a)
  let right := trees.filter (fun t => profile t = b)
  let mk : α × α → Sym2 α := fun t => Sym2.mk t.1 t.2
  have image_eq : profilePair trees profile a b = (left ×ˢ right).image mk := by
    ext children
    induction children using Sym2.ind with
    | _ x y =>
      simp only [profilePair, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.map_mk, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨hx, hy⟩, ha | hb⟩
        · exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hx,ha.1⟩, Finset.mem_filter.mpr ⟨hy,ha.2⟩⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(y,x), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hy,hb.2⟩, Finset.mem_filter.mpr ⟨hx,hb.1⟩⟩, Sym2.eq_swap⟩
      · intro h
        obtain ⟨⟨u,v⟩, hm, hm'⟩ := Finset.mem_image.mp h
        obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
        obtain ⟨hut,hua⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvt,hvb⟩ := Finset.mem_filter.mp hv
        rcases Sym2.eq_iff.mp hm' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨⟨hut,hvt⟩, Or.inl ⟨hua,hvb⟩⟩
        · exact ⟨⟨hvt,hut⟩, Or.inr ⟨hvb,hua⟩⟩
  have inj : Set.InjOn mk (↑(left ×ˢ right) : Set (α × α)) := by
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
      obtain ⟨hy',hx'⟩ := Finset.mem_product.mp hu
      exact (hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)).elim
  rw [image_eq, Finset.card_image_of_injOn inj, Finset.card_product]

def nextMarkRow (k : ℕ) (previous : List ℕ) : List ℕ :=
  (List.range (k+1)).map fun j =>
    ((List.range (j+1)).foldl
      (fun n i => n + (previous.getD i 0) * (previous.getD (j-i) 0)) 0 +
      if j % 2 = 0 then previous.getD (j/2) 0 else 0) / 2

/-- Burnside's two-daughter recurrence, truncated to at most k marked sites. -/
def markRow (k h : ℕ) : List ℕ :=
  Nat.rec ((List.range (k+1)).map (fun j => if j ≤ 1 then 1 else 0))
    (fun _ previous => nextMarkRow k previous) h

/-- The depth-two leaf distinguishes one height-five subtree, leaving an
unordered height-six pair of the other two. -/
def firstNonbalancedCount : ℕ :=
  let left := markRow 9 5
  let right := markRow 9 6
  (List.range 10).foldl (fun n i => n + (left.getD i 0) * (right.getD (9-i) 0)) 0

theorem marking_example_184 : firstNonbalancedCount = 26463 := by decide

end DepthMin
