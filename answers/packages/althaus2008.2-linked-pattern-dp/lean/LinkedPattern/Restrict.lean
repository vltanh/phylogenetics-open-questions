module

public import LinkedPattern.Short

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


variable {Z : Type*}

def graft (g : X → Option (Tree Y)) : Tree X → Option (Tree Y)
  | .tip x => g x
  | .fork l r => joined (graft g l) (graft g r)

theorem graft_join (g : X → Option (Tree Y)) (l r : Option (Tree X)) :
    (joined l r).bind (graft g) = joined (l.bind (graft g)) (r.bind (graft g)) := by
  cases l with
  | none => cases r <;> rfl
  | some a =>
    cases r with
    | some b => rfl
    | none =>
      change graft g a = joined (graft g a) none
      cases graft g a <;> rfl

theorem graft_chain (g : X → Option (Tree Y)) (h : Y → Option (Tree Z)) (t : Tree X) :
    (graft g t).bind (graft h) = graft (fun x => (g x).bind (graft h)) t := by
  induction t with
  | tip => rfl
  | fork l r ih jh => rw [graft,graft_join,ih,jh];rfl

def dropTip (p : X → Bool) (x : X) := if p x then some (Tree.tip x) else none

def cut (p : X → Bool) := graft (dropTip p)

@[simp] theorem cut_names (p : X → Bool) (t : Tree X) :
    names (cut p t) = (tips t).filter p := by
  unfold cut
  induction t with
  | tip x => cases b : p x <;> simp [graft,dropTip,b,names,tips]
  | fork l r ih jh => rw [graft,names_join,ih,jh,tips,List.filter_append]

def attach (R : Option (Tree X)) (c : Bool) : X ⊕ Bool → Option (Tree X)
  | .inl x => some (.tip x)
  | .inr k => if k = c then R else none

def keepTags (p : X → Bool) : X ⊕ Bool → Bool
  | .inl x => p x
  | .inr _ => true

theorem graft_display (R : Tree X) (c : Bool) :
    display R c = graft (attach (some R) c) := by
  funext t
  induction t with
  | tip z => cases z <;> rfl
  | fork l r ih jh => rw [display,ih,jh];rfl

theorem restrict_display (p : X → Bool) (R : Tree X) (c : Bool) (t : Tree (X ⊕ Bool)) :
    (display R c t).bind (cut p) =
      (cut (keepTags p) t).bind (graft (attach (cut p R) c)) := by
  rw [graft_display]
  unfold cut
  rw [graft_chain,graft_chain]
  congr 2
  funext z
  cases z with
  | inl x => cases e : p x <;> simp [keepTags,dropTip,attach,graft,e]
  | inr k => by_cases e : k = c <;> simp [keepTags,dropTip,attach,e,graft]

theorem kept_backbone (p : X → Bool) (h : Both t') :
    ∃ w, cut (keepTags p) t' = some w ∧ tips w = (tips t').filter (keepTags p) ∧
      Both w ∧ backboneTips w = (backboneTips t').filter p := by
  have u := cut_names (keepTags p) t'
  have v : ∀ k, Sum.inr k ∈ (tips t').filter (keepTags p) :=
    fun k => List.mem_filter.mpr ⟨h k,rfl⟩
  cases e : cut (keepTags p) t' with
  | none =>
    have a := v false
    rw [←u,e,names] at a
    contradiction
  | some w =>
    rw [e,names] at u
    refine ⟨w,rfl,u,fun k => by rw [u];exact v k,?_⟩
    unfold backboneTips
    rw [u]
    generalize tips t' = z
    induction z with
    | nil => rfl
    | cons y ys ih =>
      cases y with
      | inl x => cases z : p x <;> simp [keepTags,z,ih]
      | inr k => simp [List.filter_cons,keepTags,ih]

variable [Fintype A] [Nonempty A] [DecidableEq A]

theorem cut_le (col : X → A) (p : X → Bool) {s : Tree X} (e : cut p t = some s) :
    let f := fun x => ({col x} : Finset A)
    rootValue f s ≤ rootValue f t ∧ ∀ a, edgeValue f s a ≤ edgeValue f t a := by
  let f := fun x => ({col x} : Finset A)
  induction t generalizing s with
  | tip x =>
    change dropTip p x = some s at e
    rw [dropTip] at e
    split at e
    · cases e; exact ⟨le_rfl,fun _ => le_rfl⟩
    contradiction
  | fork l r ih jh =>
    change joined (cut p l) (cut p r) = some s at e
    obtain ⟨z,hz⟩ := root_choice f l r
    change rootValue f s ≤ rootValue f (.fork l r) ∧ ∀ a, edgeValue f s a ≤ edgeValue f (.fork l r) a
    cases u : cut p l <;> cases v : cut p r <;> rw [u,v] at e
    · contradiction
    · cases e
      have H := (jh v).2
      refine ⟨(root_le_edge (singleton_ok col s) z).trans ((H z).trans ?_),?_⟩
      · dsimp only [f] at *;omega
      intro a
      obtain ⟨b,h⟩ := edge_choice f l r a
      apply (triangle (singleton_ok col s) a b).trans
      have : edgeValue f s b ≤ _ := H b
      dsimp only [f] at *;omega
    · cases e
      have H := (ih u).2
      refine ⟨(root_le_edge (singleton_ok col s) z).trans ((H z).trans ?_),?_⟩
      · dsimp only [f] at *;omega
      intro a
      obtain ⟨b,h⟩ := edge_choice f l r a
      apply (triangle (singleton_ok col s) a b).trans
      have : edgeValue f s b ≤ _ := H b
      dsimp only [f] at *;omega
    cases e
    rename_i x y
    constructor
    · rw [hz]
      exact (root_at f x y z).trans (Nat.add_le_add ((ih u).2 z) ((jh v).2 z))
    intro a
    obtain ⟨b,h⟩ := edge_choice f l r a
    rw [h]
    exact (edge_at f x y a b).trans
      (Nat.add_le_add (Nat.add_le_add_left ((ih u).2 b) _) ((jh v).2 b))

theorem cut_display_le (p : X → Bool) (h : Both t') (R : Tree X) (k : Bool)
    {s : Tree X} (e : (display R k t').bind (cut p) = some s) (col : X → A) :
    rootValue (fun x => {col x}) s ≤ displayCost ⟨R,t'⟩ col k := by
  obtain ⟨a,d⟩ := has_display (h k) R
  rw [d,Option.bind_some] at e
  simp only [displayCost,d]
  exact (cut_le col p e).1

variable [DecidableEq X] {s T : Finset X}

theorem project (sub : s ⊆ T) (hn : 4 ≤ s.card) (h : N.admissible T)
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] :
    ∃ (M : Network X) (f : Bool → Bool), M.admissible s ∧ (f = id ∨ f = fun _ => false) ∧
      ∀ (col : X → A) (k : Bool), displayCost M col (f k) ≤ displayCost N col k := by
  rcases N with ⟨R,b⟩
  let p : X → Bool := fun x => decide (x ∈ s)
  let ls := tips R ++ backboneTips b
  have dn : ls.Nodup := h.2.2.2.2.2.2.1
  have eq : ls.toFinset = T := h.2.2.2.2.2.2.2
  have d := dn.filter p
  have e : (ls.filter p).toFinset = s := by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,p,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (eq.symm ▸ sub hx),hx⟩⟩
  have bc : Both b := h.tags
  obtain ⟨w,u,z,bw,g⟩ := kept_backbone p bc
  have wd : (tips w).Nodup := z.symm ▸ h.1.filter (keepTags p)
  have pr (k : Bool) := restrict_display p R k b
  simp only [u,Option.bind_some] at pr
  simp only [ls,List.filter_append,←cut_names p R,←g] at d e
  cases r : cut p R with
  | some a =>
    simp only [r,names] at d e
    obtain ⟨M,f,v,i,q⟩ := legalize a w wd bw d e hn A
    refine ⟨M,f,v,i,fun col k => ?_⟩
    obtain ⟨t,m⟩ := has_display (bw k) a
    rw [q]
    simp only [displayCost,m]
    apply cut_display_le p bc R k _ col
    rw [pr,r,←graft_display,m]
  | none =>
    have c : ∀ k : Bool, attach (none : Option (Tree X)) k = attach none false := by
      intro k
      funext y
      cases y <;> simp [attach]
    have same (k : Bool) : (display R k b).bind (cut p) = (display R false b).bind (cut p) := by
      rw [pr,pr,r,c]
    have np := (display_perm h.1 bc false R).filter p
    have qr : names ((display R false b).bind (cut p)) = (names (display R false b)).filter p := by
      obtain ⟨a,z⟩ := has_display (bc false) R
      rw [z,Option.bind_some,cut_names,names]
    rw [←qr] at np
    have nd : (names ((display R false b).bind (cut p))).Nodup := np.nodup_iff.mpr (dn.filter p)
    have se : (names ((display R false b).bind (cut p))).toFinset = s := by
      apply (permFin np).trans
      simpa only [List.filter_append,cut_names,g] using e
    cases y : (display R false b).bind (cut p) with
    | none =>
      simp [y,names] at se
      rw [←se,card_empty] at hn
      omega
    | some t =>
      rw [y,names] at nd se
      have sz := hn
      rw [←se,List.toFinset_card_of_nodup nd] at sz
      obtain ⟨M,v,q⟩ := tree_network A sz nd
      refine ⟨M,fun _ => false,se ▸ v,Or.inr rfl,fun col k => ?_⟩
      rw [q]
      exact cut_display_le p bc R k ((same k).trans y) col

end
end LinkedPattern
