module

public import RepresentativeLadder.Defs
import all RepresentativeLadder.Defs

namespace RepresentativeLadder

private def height : Node → ℕ
  | .root => 0
  | .left i => 3*i+1
  | .right i => 3*i+3
  | .chain .rootRight _ => 1
  | .chain (.cross i) _ => 3*i+2
  | .chain (.rightEdge i) _ => 3*i+4
  | _ => 0

private def pos : Node → ℕ
  | .chain _ i => i
  | _ => 0

private def precedes (x y : Node) : Prop :=
  height x < height y ∨ (height x = height y ∧ pos x < pos y)

private theorem link {G : Node → Node → Prop} {x y : Node} {p : List Node}
    (h : RootPath G x p) (e : G x y) (fresh : y ∉ p) : RootPath G y (p ++ [y]) := by
  obtain ⟨a,b,c,d⟩ := h
  have ne : p ≠ [] := by rintro rfl; simp at a
  refine ⟨by rw [List.head?_append_of_ne_nil _ ne]; exact a, by simp, ?_, ?_⟩
  · simp [List.nodup_append, c]
    rintro _ hz rfl
    exact fresh hz
  · intro u v huv
    have eq : (p ++ [y]).zip ((p ++ [y]).drop 1) = p.zip (p.drop 1) ++ [(x,y)] := by
      rw [List.drop_append_of_le_length (List.length_pos_iff.mpr ne)]
      obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp b
      have len : q.length = ((q ++ [x]).drop 1).length := by simp
      rw [List.append_assoc, List.zip_append len, show (q ++ [x]).zip ((q ++ [x]).drop 1) =
          q.zip ((q ++ [x]).drop 1) from by
            simpa using (List.zip_append (r₁ := [x]) (r₂ := []) len)]
      rfl
    rw [eq, List.mem_append, List.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with h|⟨rfl, rfl⟩
    · exact d u v h
    · exact e

private def watch : Node → Prop
  | .left 0 | .right _ | .chain (.cross _) 0 => True
  | _ => False

variable {s : ℕ} {C E : Fin s → ℕ} {f : ℕ → Bool} {v x y : Node} {P Q : Prop}

private def seen (C E : Fin s → ℕ) (f : ℕ → Bool) (v x : Node) (P : Prop) : Prop :=
  ∃ p, RootPath (switchedArc s C E f) x p ∧ (v ∈ p ↔ P) ∧
    ∀ z ∈ p, z = x ∨ precedes z x

private theorem seen.iff (h : seen C E f v x P) (e : P ↔ Q) : seen C E f v x Q := by
  rwa [←e]

private theorem seen.step (h : seen C E f v x P) (a : ladderArc s C E x y)
    (g : match y with | .right i => rightParent x = f i | _ => True)
    (inc : precedes x y) : seen C E f v y (P ∨ v = y) := by
  obtain ⟨p, hp, hv, hb⟩ := h
  have prev (z : Node) (hz : z ∈ p) : precedes z y := by
    rcases hb z hz with rfl|h'
    · exact inc
    unfold precedes at *
    omega
  have fresh : y ∉ p := by
    intro hy
    have t := prev _ hy
    unfold precedes at t
    omega
  refine ⟨p ++ [y], link hp ⟨a,by cases y <;> exact g⟩ fresh, by simp [hv], ?_⟩
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  exact hz.elim (fun h₁ => .inr (prev _ h₁)) .inl

private theorem beginSeen (C E : Fin s → ℕ) (f : ℕ → Bool) (hv : watch v) :
    seen C E f v .root False := by
  refine ⟨[.root], by simp [RootPath], ?_, by simp⟩
  have h : v ≠ .root := by rintro rfl; contradiction
  simp [h]

private theorem leftSeen (C E : Fin s → ℕ) (f : ℕ → Bool) (hv : watch v) (i : ℕ)
    (hi : i < 2*s) : seen C E f v (.left i) (v = .left 0) := by
  induction i with
  | zero =>
    exact ((beginSeen C E f hv).step (y := .left 0) (Or.inl ⟨rfl,rfl⟩) trivial
      (.inl (by simp [height]))).iff (by simp)
  | succ i ih =>
    have hn : v ≠ .left (i+1) := by rintro rfl; contradiction
    exact ((ih (by omega)).step (y := .left (i+1)) (.inr (.inl ⟨i,hi,rfl,rfl⟩)) trivial
      (by simp [precedes, height, pos])).iff (by simp [hn])

private theorem chainSeen {t : Slot} (ok : enabled s t) (hv : watch v)
    (h : seen C E f v (endpoints s t).1 P)
    (inc : height (endpoints s t).1 < height (.chain t 0))
    {k : ℕ} (hk : k < sideSize s C E t) :
    seen C E f v (.chain t k) (P ∨ v = .chain t 0) := by
  induction k with
  | zero =>
    refine h.step (.inr (.inr (.inr ⟨t,ok, .inr (.inl ⟨hk,rfl,rfl⟩)⟩))) trivial (.inl inc)
  | succ k ih =>
    have hn : v ≠ .chain t (k+1) := by
      rintro rfl
      cases t <;> contradiction
    have p := (ih (by omega)).step (y := .chain t (k+1))
      (.inr (.inr (.inr ⟨t,ok,.inr (.inr (.inl ⟨k,hk,rfl,rfl⟩))⟩))) trivial
      (.inr ⟨by cases t <;> rfl, Nat.lt_succ_self k⟩)
    exact p.iff (by simp [hn])

private theorem exitSeen {t : Slot} {j : ℕ} (ok : enabled s t) (hv : watch v)
    (h : seen C E f v (endpoints s t).1 P)
    (inc : height (endpoints s t).1 < height (.chain t 0))
    (out : height (.chain t 0) < height (.right j))
    (target : (endpoints s t).2 = .right j)
    (hf : rightParent (endpoints s t).1 = f j)
    (hf' : ∀ k, rightParent (.chain t k) = f j) :
    seen C E f v (.right j)
      (P ∨ (0 < sideSize s C E t ∧ v = .chain t 0) ∨ v = .right j) := by
  by_cases z : sideSize s C E t = 0
  · have p := h.step (y := .right j)
      (.inr (.inr (.inr ⟨t,ok,.inl ⟨z,rfl,target.symm⟩⟩))) hf (.inl (lt_trans inc out))
    exact p.iff (by simp [z])
  · have pos' := Nat.pos_of_ne_zero z
    have a := chainSeen ok hv h inc (k := sideSize s C E t - 1) (by omega)
    have p := a.step (y := .right j)
      (.inr (.inr (.inr ⟨t,ok,.inr (.inr (.inr (.inl ⟨pos',rfl,target.symm⟩)))⟩))) (hf' _)
      (.inl (by cases t <;> exact out))
    exact p.iff (by simp [pos', or_assoc])

private theorem rightSeen {i j : ℕ} (hv : watch v) (h : seen C E f v (.right i) P)
    (hij : i ≤ j) (hj : j < 2*s) (hf : ∀ a, i < a → a ≤ j → f a = true) :
    seen C E f v (.right j) (P ∨ ∃ a, i < a ∧ a ≤ j ∧ v = .right a) := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact h.iff (by exact ⟨Or.inl, fun u => u.elim id (by rintro ⟨a,ha,hb,_⟩; omega)⟩)
  | succ j hij ih =>
    have hv' : v ≠ .chain (.rightEdge j) 0 := by rintro rfl; contradiction
    have a := ih (by omega) (fun k h₁ h₂ => hf k h₁ (by omega))
    have g := (hf (j+1) (by omega) le_rfl).symm
    have b := exitSeen (t := .rightEdge j) (j := j+1) (s := s)
      (by simp [enabled]; omega) hv a
      (by simp [endpoints, height]) (by simp [height]; omega) rfl g (fun _ => g)
    refine b.iff ?_
    simp only [hv', and_false, false_or]
    constructor
    · rintro ((p|⟨k,hk,hk',rfl⟩)|rfl)
      · exact .inl p
      · exact .inr ⟨k,hk,by omega,rfl⟩
      · exact .inr ⟨_,by omega,le_rfl,rfl⟩
    · rintro (p|⟨k,hk,hk',rfl⟩)
      · exact .inl (.inl p)
      · by_cases e : k = j+1
        · exact .inr (by rw [e])
        · exact .inl (.inr ⟨k,hk,by omega,rfl⟩)

private def traced (C E : Fin s → ℕ) (f : ℕ → Bool) (v x : Node) (P : Prop) : Prop :=
  ∃ p, RootPath (switchedArc s C E f) x p ∧ (v ∈ p ↔ P)

private theorem leafSeen {t : Slot} {k : ℕ} (ok : enabled s t) (hv : watch v)
    (h : seen C E f v (endpoints s t).1 P)
    (inc : height (endpoints s t).1 < height (.chain t 0))
    (hk : k < sideSize s C E t) :
    traced C E f v (.leaf t k) (P ∨ v = .chain t 0) := by
  obtain ⟨p,hp,hm,hb⟩ := chainSeen ok hv h inc hk
  have hv' : v ≠ .leaf t k := by rintro rfl; contradiction
  have fresh : .leaf t k ∉ p := by
    intro he
    obtain ⟨r,t',heq⟩ := List.mem_iff_append.mp he
    subst p
    rcases t' with _|⟨u,us⟩
    · have := hp.2.1
      simp at this
    · have a := hp.2.2.2 (.leaf t k) u (by
        clear hp hm hb he
        induction r with
        | nil => simp
        | cons b r ih =>
          cases r with
          | nil => simp
          | cons c r => exact List.mem_cons.mpr (.inr ih))
      simp [switchedArc, ladderArc] at a
      obtain ⟨⟨w,_,hw⟩,_⟩ := a
      cases w <;> simp [endpoints] at hw
  refine ⟨p ++ [.leaf t k], link hp ⟨?_, trivial⟩ fresh, by simp [hv',hm]⟩
  exact .inr (.inr (.inr ⟨t,ok,.inr (.inr (.inr (.inr ⟨k,hk,rfl,rfl⟩)))⟩))

private theorem earlyTrace (C E : Fin s → ℕ) (f : ℕ → Bool) (hv : watch v)
    (i : Fin s) {a : ℕ} (ha : a < C i) :
    traced C E f v (earlyLeaf i a) (v = .left 0 ∨ v = .chain (.cross i.val) 0) := by
  exact leafSeen (t := .cross i.val) (by simp [enabled];omega) hv
    (leftSeen C E f hv i.val (by omega)) (by simp [endpoints,height])
    (by simpa [sideSize, i.isLt] using ha)

private theorem lateTrace (hv : watch v) (i : Fin s) {a : ℕ} (ha : a < E i)
    (h : seen C E f v (.right (s+i.val)) P) : traced C E f v (lateLeaf i a) P := by
  have hv' : v ≠ .chain (.rightEdge (s+i.val)) 0 := by rintro rfl; contradiction
  have h' := leafSeen (t := .rightEdge (s+i.val)) (k := a) (s := s)
    (by simp [enabled];omega) hv h (by simp [endpoints,height])
    (by simpa [sideSize, i.isLt] using ha)
  simpa only [hv', or_false, lateLeaf] using h'

private theorem rightTrace (C E : Fin s → ℕ) (f : ℕ → Bool) (hv : watch v)
    (i : Fin s) {a : ℕ} (ha : a < E i) (hf : ∀ k, k ≤ s+i.val → f k = true) :
    traced C E f v (lateLeaf i a) (∃ k, k ≤ s+i.val ∧ v = .right k) := by
  have g := (hf 0 (by omega)).symm
  have p := exitSeen (t := .rootRight) (j := 0) (s := s) trivial hv (beginSeen C E f hv)
    (by simp [endpoints,height]) (by simp [height]) rfl g (fun _ => g)
  apply lateTrace hv i ha
  refine (rightSeen hv p (j := s+i.val) (by omega) (by omega) (fun k _ => hf k)).iff ?_
  have h : v ≠ .chain .rootRight 0 := by rintro rfl; contradiction
  simp only [h, and_false, false_or]
  constructor
  · rintro (rfl|⟨k,_,hk,rfl⟩)
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨k,hk,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨k+1,by omega,hk,rfl⟩

private theorem crossTrace (C E : Fin s → ℕ) (f : ℕ → Bool) (hv : watch v)
    {j : ℕ} (i : Fin s) {a : ℕ} (ha : a < E i) (hj : j ≤ s+i.val)
    (hf : f j = false) (hg : ∀ k, j < k → k ≤ s+i.val → f k = true) :
    traced C E f v (lateLeaf i a)
      ((v = .left 0 ∨ (0 < sideSize s C E (.cross j) ∧ v = .chain (.cross j) 0)
        ∨ v = .right j) ∨ ∃ k, j < k ∧ k ≤ s+i.val ∧ v = .right k) := by
  have p := exitSeen (t := .cross j) (j := j) (s := s) (by simp [enabled];omega) hv
    (leftSeen C E f hv j (by omega)) (by simp [endpoints,height]) (by simp [height])
    rfl hf.symm (fun _ => hf.symm)
  exact lateTrace hv i ha (rightSeen hv p hj (by omega) hg)

private theorem showDisplay {z : Node} {R : Prop}
    (hx : traced C E f v x P) (hy : traced C E f v y Q) (hz : traced C E f v z R)
    (a : P) (b : Q) (c : ¬R) : Displays s C E x y z := by
  obtain ⟨px,hp,ep⟩ := hx
  obtain ⟨py,hq,eq⟩ := hy
  obtain ⟨pz,hr,er⟩ := hz
  exact ⟨f,px,py,pz,hp,hq,hr,v,ep.mpr a,eq.mpr b,fun t => c (er.mp t)⟩

@[expose] public section

theorem two_early_one_late {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (_he : ∀ t, 0 < late t)
    (i j k : Fin s) (different : i ≠ j) (a b c : ℕ)
    (ha : a < early i) (hb : b < early j) (hx : c < late k) :
    AllThree early late (earlyLeaf i a) (earlyLeaf j b) (lateLeaf k c) := by
  refine ⟨?_,?_,?_⟩
  · let f := fun _ : ℕ => true
    have hv : watch (.left 0) := trivial
    exact showDisplay (earlyTrace early late f hv i ha) (earlyTrace early late f hv j hb)
      (rightTrace early late f hv k hx (by intros; rfl)) (by simp) (by simp) (by simp)
  · let f := fun x : ℕ => decide (x ≠ i.val)
    have hv : watch (.chain (.cross i.val) 0) := trivial
    refine showDisplay (earlyTrace early late f hv i ha)
      (crossTrace early late f hv (j := i.val) k hx (by omega) (by simp [f])
        (by intro u hu _; simp [f,ne_of_gt hu])) (earlyTrace early late f hv j hb)
      (by simp) ?_ ?_
    · simp [sideSize, i.isLt, hc]
    · simp [Fin.val_ne_of_ne different]
  · let f := fun x : ℕ => decide (x ≠ j.val)
    have hv : watch (.chain (.cross j.val) 0) := trivial
    refine showDisplay (earlyTrace early late f hv j hb)
      (crossTrace early late f hv (j := j.val) k hx (by omega) (by simp [f])
        (by intro u hu _; simp [f,ne_of_gt hu])) (earlyTrace early late f hv i ha)
      (by simp) ?_ ?_
    · simp [sideSize, j.isLt, hc]
    · simp [Fin.val_ne_of_ne different.symm]

theorem one_early_two_late {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (_he : ∀ t, 0 < late t)
    (i j k : Fin s) (ordered : j < k) (a b c : ℕ)
    (ha : a < early i) (hb : b < late j) (hx : c < late k) :
    AllThree early late (earlyLeaf i a) (lateLeaf j b) (lateLeaf k c) := by
  refine ⟨?_,?_,?_⟩
  · let f := fun x : ℕ => decide (x ≠ i.val ∧ x ≠ s+k.val)
    have hv : watch (.chain (.cross i.val) 0) := trivial
    refine showDisplay (earlyTrace early late f hv i ha)
      (crossTrace early late f hv (j := i.val) j hb (by omega) (by simp [f])
        (by intro u hu hu'; simp [f]; omega))
      (crossTrace early late f hv (j := s+k.val) k hx le_rfl (by simp [f])
        (by intro u hu hu'; omega)) (by simp) ?_ ?_
    · simp [sideSize, i.isLt, hc]
    · simp [show i.val ≠ s+k.val by omega]
  · let f := fun x : ℕ => decide (x ≠ s+k.val)
    have hv : watch (.left 0) := trivial
    exact showDisplay (earlyTrace early late f hv i ha)
      (crossTrace early late f hv (j := s+k.val) k hx le_rfl (by simp [f])
        (by intro u hu hu'; omega))
      (rightTrace early late f hv j hb (by intro u hu; simp [f]; omega))
      (by simp) (by simp) (by simp)
  · let f := fun _ : ℕ => true
    have hv : watch (.right 0) := trivial
    exact showDisplay (rightTrace early late f hv j hb (by intros; rfl))
      (rightTrace early late f hv k hx (by intros; rfl)) (earlyTrace early late f hv i ha)
      ⟨0,by omega,rfl⟩ ⟨0,by omega,rfl⟩ (by simp)

theorem late_adjacent_pairs {s : ℕ} (early late : Fin s → ℕ)
    (_hc : ∀ t, 0 < early t) (_he : ∀ t, 0 < late t)
    (i j k : Fin s) (hij : i < j) (hjk : j < k) (a b c : ℕ)
    (ha : a < late i) (hb : b < late j) (hx : c < late k) :
    Displays s early late (lateLeaf i a) (lateLeaf j b) (lateLeaf k c) ∧
    Displays s early late (lateLeaf j b) (lateLeaf k c) (lateLeaf i a) := by
  constructor
  · let f := fun x : ℕ => decide (x ≠ s+k.val)
    have hv : watch (.right 0) := trivial
    exact showDisplay (rightTrace early late f hv i ha (by intro u hu; simp [f]; omega))
      (rightTrace early late f hv j hb (by intro u hu; simp [f]; omega))
      (crossTrace early late f hv (j := s+k.val) k hx le_rfl (by simp [f])
        (by intro u hu hu'; omega)) ⟨0,by omega,rfl⟩ ⟨0,by omega,rfl⟩
      (by simp; omega)
  · let f := fun _ : ℕ => true
    have hv : watch (.right (s+j.val)) := trivial
    exact showDisplay (rightTrace early late f hv j hb (by intros; rfl))
      (rightTrace early late f hv k hx (by intros; rfl))
      (rightTrace early late f hv i ha (by intros; rfl))
      ⟨_,le_rfl,rfl⟩ ⟨_,by omega,rfl⟩ (by simp; omega)

end

end RepresentativeLadder
