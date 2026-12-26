module
public import RootFan.Defs
import all RootFan.Defs
public section
namespace RootFan

open Finset Relation

private def apex (E : Nat → Nat → Prop) (A : Taxa) (z u v : Nat) : Prop :=
  E u v ∨ (u = z ∧ v ∈ A) ∨ (v = z ∧ u ∈ A)

private theorem map_walk {E F : Nat → Nat → Prop} (f : Nat → Nat)
    (hm : ∀ a b, E a b → ReflTransGen F (f a) (f b))
    {a b : Nat} (h : ReflTransGen E a b) : ReflTransGen F (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (hm _ _ hbc)

private theorem apex_right_mem {E A z v} (hz : z ∉ A)
    (hrow : ∀ w, ¬ E z w) (he : apex E A z z v) : v ∈ A := by
  rcases he with hh | ⟨_, ha⟩ | ⟨_, ha⟩
  · exact (hrow _ hh).elim
  · exact ha
  · exact (hz ha).elim

private theorem apex_left_mem {E A z u} (hz : z ∉ A)
    (hcol : ∀ w, ¬ E w z) (he : apex E A z u z) : u ∈ A := by
  rcases he with hh | ⟨_, ha⟩ | ⟨_, ha⟩
  · exact (hcol _ hh).elim
  · exact (hz ha).elim
  · exact ha

private theorem remove_clique_apex
    {E G H : Nat → Nat → Prop} {V A : Taxa} {z n : Nat}
    (hzA : z ∉ A)
    (hrow : ∀ w, ¬ E z w) (hcol : ∀ w, ¬ E w z)
    (mono : ∀ u v, E u v → G u v)
    (clique : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G u v)
    (small : A.card ≤ 2) (hloop : ∀ i j, H i j → i ≠ j)
    (neighbors : ∀ i < n, ∃ J : Finset Nat, 3 ≤ J.card ∧
      ∀ j ∈ J, j < n ∧ i ≠ j ∧ H i j)
    (hm : HasMinor (apex E A z) (insert z V) n H) :
    HasMinor G V n H := by
  classical
  obtain ⟨branch, hb, disjoint, edge⟩ := hm
  have any_other (i : Nat) (hi : i < n) : (branch i |>.erase z).Nonempty := by
    by_contra no_other
    have all_z (u : Nat) (hu : u ∈ branch i) : u = z := by
      by_contra hne
      exact no_other ⟨u, mem_erase.mpr ⟨hne, hu⟩⟩
    obtain ⟨J, hjcard, hj⟩ := neighbors i hi
    have witnesses (j : Nat) (hjmem : j ∈ J) : ∃ v ∈ branch j, v ∈ A := by
      obtain ⟨u, hu, v, hv, huv⟩ := edge i hi j (hj j hjmem).1 (hj j hjmem).2.2
      rw [all_z u hu] at huv
      exact ⟨v, hv, apex_right_mem hzA hrow huv⟩
    let chosen (j : Nat) := if h : j ∈ J then (witnesses j h).choose else z
    have mem_chosen (j : Nat) (hjmem : j ∈ J) : chosen j ∈ branch j ∧ chosen j ∈ A := by
      simpa only [chosen, dite_eq_left hjmem] using (witnesses j hjmem).choose_spec
    have bound : J.card ≤ A.card := by
      apply Finset.card_le_card_of_injOn chosen
      · intro j hjmem
        exact (mem_chosen j hjmem).2
      · intro j hjmem j' hjmem' same
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint j (hj j hjmem).1 j' (hj j' hjmem').1 hne)
          (mem_chosen j hjmem).1 (same ▸ (mem_chosen j' hjmem').1)
    omega
  have neighbor_inside (i : Nat) (hi : i < n) (hz : z ∈ branch i) :
      ∃ w ∈ branch i, w ∈ A := by
    obtain ⟨u, hu⟩ := any_other i hi
    obtain hzu | ⟨w, he, _⟩ := ((hb i hi).2.2 z hz u (mem_erase.mp hu).2).cases_head
    · exact ((mem_erase.mp hu).1 hzu.symm).elim
    · exact ⟨w, he.2.1, apex_right_mem hzA hrow he.2.2⟩
  refine ⟨fun i => (branch i).erase z, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨any_other i hi, ?_, ?_⟩
    · intro u hu
      exact (mem_insert.mp ((hb i hi).2.1 (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
    · intro a ha b hbmem
      obtain ⟨s, hsB, hsA_cond⟩ : ∃ s ∈ branch i, z ∈ branch i → s ∈ A := by
        by_cases hz : z ∈ branch i
        · obtain ⟨s, hsB, hsA⟩ := neighbor_inside i hi hz
          exact ⟨s, hsB, fun _ => hsA⟩
        · exact ⟨a, (mem_erase.mp ha).2, fun h => (hz h).elim⟩
      have hsz : s ≠ z := by
        intro he
        subst s
        exact hzA (hsA_cond hsB)
      let f (w : Nat) := if w = z then s else w
      have maps (w : Nat) (hw : w ∈ branch i) : f w ∈ (branch i).erase z := by
        by_cases hwz : w = z
        · simp [f, hwz, hsz, hsB]
        · simp [f, hwz, hw]
      have hsstep (u v : Nat) (huv : u ∈ branch i ∧ v ∈ branch i ∧ apex E A z u v) :
          ReflTransGen (fun a b => a ∈ (branch i).erase z ∧ b ∈ (branch i).erase z ∧ G a b)
            (f u) (f v) := by
        have makeStep : G (f u) (f v) →
            ReflTransGen (fun a b => a ∈ (branch i).erase z ∧ b ∈ (branch i).erase z ∧ G a b)
              (f u) (f v) := fun h => .single ⟨maps u huv.1, maps v huv.2.1, h⟩
        by_cases hu : u = z
        · subst u
          have hvA := apex_right_mem hzA hrow huv.2.2
          have hv : v ≠ z := fun h => hzA (h ▸ hvA)
          by_cases hvS : v = s
          · simpa only [f, ite_eq_left rfl, hvS, ite_eq_right hsz] using
              (ReflTransGen.refl : ReflTransGen _ s s)
          · exact makeStep (by simpa [f, hv] using clique s (hsA_cond huv.1) v hvA (Ne.symm hvS))
        · by_cases hv : v = z
          · subst v
            have huA := apex_left_mem hzA hcol huv.2.2
            by_cases huS : u = s
            · simpa only [f, ite_eq_left rfl, huS, ite_eq_right hsz] using
                (ReflTransGen.refl : ReflTransGen _ s s)
            · exact makeStep (by simpa [f, hu] using clique u huA s (hsA_cond huv.2.1) huS)
          · rcases huv.2.2 with original | ⟨eq, _⟩ | ⟨eq, _⟩
            · exact makeStep (by simpa [f, hu, hv] using mono _ _ original)
            · exact (hu eq).elim
            · exact (hv eq).elim
      have pwalk := map_walk f hsstep ((hb i hi).2.2 a (mem_erase.mp ha).2 b (mem_erase.mp hbmem).2)
      simpa [f, (mem_erase.mp ha).1, (mem_erase.mp hbmem).1] using pwalk
  · intro i hi j hj hij
    exact (disjoint i hi j hj hij).mono (erase_subset z _) (erase_subset z _)
  · intro i hi j hj hij
    obtain ⟨u, hu, v, hv, huv⟩ := edge i hi j hj hij
    have ban := Finset.disjoint_left.mp (disjoint i hi j hj (hloop i j hij))
    by_cases huz : u = z
    · subst u
      have hvA := apex_right_mem hzA hrow huv
      obtain ⟨s, hs, hsA⟩ := neighbor_inside i hi hu
      exact ⟨s, mem_erase.mpr ⟨fun h => hzA (h ▸ hsA), hs⟩,
        v, mem_erase.mpr ⟨fun h => hzA (h ▸ hvA), hv⟩,
        clique s hsA v hvA (fun h => ban hs (h ▸ hv))⟩
    · by_cases hvz : v = z
      · subst v
        have huA := apex_left_mem hzA hcol huv
        obtain ⟨s, hs, hsA⟩ := neighbor_inside j hj hv
        exact ⟨u, mem_erase.mpr ⟨huz, hu⟩, s, mem_erase.mpr ⟨fun h => hzA (h ▸ hsA), hs⟩,
          clique u huA s hsA (fun h => ban hu (h ▸ hs))⟩
      · rcases huv with orig | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨u, mem_erase.mpr ⟨huz, hu⟩, v, mem_erase.mpr ⟨hvz, hv⟩, mono _ _ orig⟩
        · exact (huz h).elim
        · exact (hvz h).elim

private theorem planar_degree_two_extension {E G : Nat → Nat → Prop} {V A : Taxa} {z : Nat}
    (fresh : z ∉ A) (hrow : ∀ w, ¬ E z w) (hcol : ∀ w, ¬ E w z)
    (mono : ∀ u v, E u v → G u v)
    (clique : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G u v)
    (small : A.card ≤ 2) (planar : Planar G V) :
    Planar (apex E A z) (insert z V) := by
  refine ⟨?_, ?_⟩
  · intro h
    apply planar.1
    refine remove_clique_apex fresh hrow hcol mono clique small (fun _ _ edge => edge) ?_ h
    intro i hi
    refine ⟨(range 5).erase i, ?_, ?_⟩
    · simp [card_erase_of_mem (mem_range.mpr hi)]
    · intro j hj
      exact ⟨mem_range.mp (mem_erase.mp hj).2, Ne.symm (mem_erase.mp hj).1, Ne.symm (mem_erase.mp hj).1⟩
  · intro h
    apply planar.2
    refine remove_clique_apex fresh hrow hcol mono clique small ?_ ?_ h
    · intro i j hij same
      subst j
      omega
    · intro i hi
      by_cases side : i < 3
      · refine ⟨{3, 4, 5}, by decide, ?_⟩
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      · refine ⟨{0, 1, 2}, by decide, ?_⟩
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega

private theorem planar_of_subgraph {E G : Nat → Nat → Prop} {U V : Taxa}
    (hUV : U ⊆ V) (mono : ∀ u v, E u v → G u v) (planar : Planar G V) : Planar E U := by
  have liftMinor {H : Nat → Nat → Prop} {n : Nat} (minor : HasMinor E U n H) :
      HasMinor G V n H := by
    obtain ⟨branch, props, separate, linked⟩ := minor
    refine ⟨branch, ?_, separate, ?_⟩
    · intro i hi
      obtain ⟨ne, inside, conn⟩ := props i hi
      refine ⟨ne, inside.trans hUV, ?_⟩
      intro u hu v hv
      exact map_walk id (fun a b h => .single ⟨h.1, h.2.1, mono a b h.2.2⟩) (conn u hu v hv)
    · intro i hi j hj hij
      obtain ⟨u, hu, v, hv, h⟩ := linked i hi j hj hij
      exact ⟨u, hu, v, hv, mono u v h⟩
  exact ⟨fun h => planar.1 (liftMinor h), fun h => planar.2 (liftMinor h)⟩

theorem one_taxon_converse (N : Network) (X : Taxa) (hr : N.root ∈ N.vertices)
    (hl : X.image N.leaf ⊆ N.vertices) (hn : X.card = 1)
    (hf : FanPlanar N X) : Terminal N X := by
  classical
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hn
  let A : Taxa := {N.root, N.leaf x}
  let G (u v : Nat) := rel N u v ∨ (u = N.root ∧ v = N.leaf x) ∨ (v = N.root ∧ u = N.leaf x)
  have fan : Planar G N.vertices := by simpa only [FanPlanar, image_singleton, mem_singleton, G] using hf
  have hsubset : A ⊆ N.vertices := by
    intro t ht
    have hleaf : N.leaf x ∈ N.vertices := hl (mem_image_of_mem N.leaf (mem_singleton_self x))
    simp only [A, mem_insert, mem_singleton] at ht
    exact ht.elim (fun h => h ▸ hr) (fun h => h ▸ hleaf)
  have hclique : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G u v := by
    intro u hu v hv different
    simp only [A, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (different rfl).elim
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact (different rfl).elim
  have small : A.card ≤ 2 := by
    unfold A
    exact (Finset.card_insert_le N.root {N.leaf x}).trans (by simp)
  let nodes := N.vertices ∪ N.arcs.image Prod.fst ∪ N.arcs.image Prod.snd
  let z := nodes.sup id + 1
  have fresh : z ∉ nodes := by
    intro hz
    have hz' := Finset.le_sup (f := id) hz
    change nodes.sup id + 1 ≤ nodes.sup id at hz'
    omega
  have hzV : z ∉ N.vertices := fun h => fresh (mem_union_left _ (mem_union_left _ h))
  have hrow (v : Nat) : ¬ rel N z v := by
    intro he
    rcases (show (z,v) ∈ N.arcs ∨ (v,z) ∈ N.arcs from he) with h | h
    · exact fresh (mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.fst h)))
    · exact fresh (mem_union_right _ (mem_image_of_mem Prod.snd h))
  have hcol (v : Nat) : ¬ rel N v z := fun h => hrow v ((show (v,z) ∈ N.arcs ∨ (z,v) ∈ N.arcs from h).elim Or.inr Or.inl)
  have hs : z ∉ A := fun hz => hzV (hsubset hz)
  have hw : ∀ (u v : Nat), rel N u v → G u v := fun _ _ => Or.inl
  refine ⟨z, hzV, ?_⟩
  simp only [image_singleton]
  change Planar (apex (rel N) A z) (insert z N.vertices)
  exact planar_degree_two_extension hs hrow hcol hw hclique small fan

private abbrev Kind := Fin 3

private def thetaArcs : Kind → Arcs :=
  ![{(0,1),(0,2),(1,3),(1,4),(3,2),(3,5),(2,4),(4,6)},
    {(0,1),(0,2),(1,3),(1,4),(3,2),(3,5),(2,7),(7,4),(7,8),(4,6)},
    {(0,1),(0,9),(9,2),(9,10),(1,3),(1,11),(11,4),(11,12),(3,2),(3,5),(2,7),(7,4),(7,8),(4,6)}]

private def thetaVertices : Kind → Taxa := ![range 7, range 9, range 13]

private def thetaTaxa : Kind → Taxa := ![{5,6},{5,6,8},{5,6,8,10,12}]

private def thetaNetwork (k : Kind) : Network :=
  ⟨thetaVertices k, thetaArcs k, 0, id⟩

private def thetaApex (k : Kind) (ap a b : Nat) : Prop :=
  rel (thetaNetwork k) a b ∨
    (a = ap ∧ b ∈ insert 0 (thetaTaxa k)) ∨
    (b = ap ∧ a ∈ insert 0 (thetaTaxa k))

private theorem connected_single (E : Nat → Nat → Prop) (v : Nat) : connectedOn E {v} := by
  intro a ha b hb
  obtain rfl := mem_singleton.mp ha
  obtain rfl := mem_singleton.mp hb
  exact .refl

private theorem connected_insert {E : Nat → Nat → Prop} {S : Taxa} {x y : Nat}
    (hc : connectedOn E S) (hy : y ∈ S) (hxy : E x y) (hyx : E y x) :
    connectedOn E (insert x S) := by
  let R := fun a b => a ∈ insert x S ∧ b ∈ insert x S ∧ E a b
  have liftWalk (u : Nat) (hu : u ∈ S) (v : Nat) (hv : v ∈ S) : ReflTransGen R u v :=
    ReflTransGen.mono (p := R)
      (fun _ _ h => ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2.1, h.2.2⟩)
      u v (hc u hu v hv)
  have xy : R x y := ⟨mem_insert_self _ _, mem_insert_of_mem hy, hxy⟩
  have yx : R y x := ⟨mem_insert_of_mem hy, mem_insert_self _ _, hyx⟩
  intro u hu v hv
  rcases mem_insert.mp hu with rfl | hu'
  · rcases mem_insert.mp hv with rfl | hv
    · exact .refl
    · exact (ReflTransGen.single xy).trans (liftWalk y hy v hv)
  · rcases mem_insert.mp hv with rfl | hv'
    · exact (liftWalk u hu' y hy).tail yx
    · exact liftWalk u hu' v hv'

private def thetaBranch (k : Kind) (ap : Nat) : Fin 6 → Taxa :=
  ![{1}, {2}, {ap}, if k = 2 then {9,0} else {0}, {5,3},
    if k = 0 then {6,4} else if k = 1 then {6,7,4} else {6,7,11,4}]

set_option maxHeartbeats 1000000 in
private theorem thetaBranch_connected (k : Kind) (ap : Nat) (i : Fin 6) :
    connectedOn (thetaApex k ap) (thetaBranch k ap i) := by
  fin_cases k <;> fin_cases i <;> simp [thetaBranch] <;> try exact connected_single _ _
  · exact connected_insert (y := 3) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
  · exact connected_insert (y := 4) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
  · exact connected_insert (y := 3) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
  · refine connected_insert (y := 4) ?_ (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
    exact connected_insert (y := 4) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
  · exact connected_insert (y := 0) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
  · exact connected_insert (y := 3) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
  · refine connected_insert (y := 4) ?_ (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
    refine connected_insert (y := 4) ?_ (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))
    exact connected_insert (y := 4) (connected_single _ _) (by decide)
      (Or.inl (by unfold rel; decide)) (Or.inl (by unfold rel; decide))

private theorem minor_of_fin_branches {G H : Nat → Nat → Prop} {V : Taxa} {n : Nat}
    (B : Fin n → Taxa)
    (proper : ∀ i, (B i).Nonempty ∧ B i ⊆ V ∧ connectedOn G (B i))
    (separate : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (linked : ∀ i j : Fin n, H i j → ∃ a ∈ B i, ∃ b ∈ B j, G a b) :
    HasMinor G V n H := by
  let branches (i : Nat) := if hi : i < n then B ⟨i, hi⟩ else ∅
  refine ⟨branches, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [branches, dif_pos hi] using proper ⟨i, hi⟩
  · intro i hi j hj hij
    have hf : (⟨i,hi⟩ : Fin n) ≠ ⟨j,hj⟩ := fun h => hij (congrArg Fin.val h)
    simpa only [branches, dif_pos hi, dif_pos hj] using separate ⟨i,hi⟩ ⟨j,hj⟩ hf
  · intro i hi j hj hij
    simpa only [branches, dif_pos hi, dif_pos hj] using linked ⟨i,hi⟩ ⟨j,hj⟩ hij

private theorem thetaApex_symm (k : Kind) (ap : Nat) : Symmetric (thetaApex k ap) := by
  intro a b h
  rcases h with h | h | h
  · exact Or.inl (Or.symm h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private def thetaLeft (ap : Nat) : Fin 3 → Nat := ![1, 2, ap]

private def thetaRight (k : Kind) (i j : Fin 3) : Nat :=
  (![![0, 3, if k = 2 then 11 else 4],
     ![if k = 2 then 9 else 0, 3, if k = 0 then 4 else 7],
     ![0, 5, 6]] : Fin 3 → Fin 3 → Nat) i j

set_option maxHeartbeats 2000000 in
private theorem thetaK33_forward (k : Kind) (ap : Nat) (i j : Fin 3) :
    ∃ a ∈ thetaBranch k ap (Fin.castLE (by decide) i),
      ∃ b ∈ thetaBranch k ap ⟨j.val + 3, by omega⟩, thetaApex k ap a b := by
  refine ⟨thetaLeft ap i, ?_, thetaRight k i j, ?_, ?_⟩
  · fin_cases i <;> simp [thetaLeft, thetaBranch, Fin.castLE]
  · fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [thetaRight, thetaBranch]
  · fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [thetaLeft, thetaRight, thetaApex, rel, thetaNetwork, thetaArcs, thetaTaxa]

set_option maxHeartbeats 2000000 in
private theorem thetaApexK33 (k : Kind) (ap : Nat) (hfresh : ap ∉ thetaVertices k) :
    HasMinor (thetaApex k ap) (insert ap (thetaVertices k)) 6
      (fun i j => (i < 3 ∧ 3 ≤ j) ∨ (j < 3 ∧ 3 ≤ i)) := by
  apply minor_of_fin_branches (thetaBranch k ap)
  · intro i
    refine ⟨?_, ?_, thetaBranch_connected k ap i⟩
    · fin_cases k <;> fin_cases i <;> simp [thetaBranch]
    · fin_cases k <;> fin_cases i <;> simp [thetaBranch, thetaVertices, Finset.insert_subset_iff]
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [thetaBranch, thetaVertices, Finset.disjoint_left] at hfresh hij ⊢ <;> omega
  · intro i j hij
    have forward (i j : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
        ∃ a ∈ thetaBranch k ap i, ∃ b ∈ thetaBranch k ap j, thetaApex k ap a b := by
      let l : Fin 3 := ⟨i.val, hi⟩
      let r : Fin 3 := ⟨j.val - 3, by omega⟩
      have hleft : Fin.castLE (by decide : 3 ≤ 6) l = i := Fin.ext rfl
      have hright : (⟨r.val + 3, by omega⟩ : Fin 6) = j := by
        apply Fin.ext
        dsimp [r]
        omega
      rw [← hleft, ← hright]
      exact thetaK33_forward k ap l r
    rcases hij with h | h
    · exact forward i j h.1 h.2
    · obtain ⟨b, hb, a, ha, hab⟩ := forward j i h.1 h.2
      exact ⟨a, ha, b, hb, thetaApex_symm _ _ hab⟩

private theorem thetaNotTerminal (k : Kind) : ¬ Terminal (thetaNetwork k) (thetaTaxa k) := by
  rintro ⟨ap, hfresh, _, noMinor⟩
  apply noMinor
  have h := thetaApexK33 k ap hfresh
  change HasMinor (fun u v => rel (thetaNetwork k) u v ∨
    (u = ap ∧ v ∈ insert 0 (thetaTaxa k)) ∨
    (v = ap ∧ u ∈ insert 0 (thetaTaxa k))) _ _ _ at h
  simpa only [thetaNetwork, image_id] using h

private def thetaOrder (v : Nat) : Nat :=
  ([0, 1, 4, 2, 7, 8, 9, 5, 10, 3, 11, 6, 12] : List Nat)[v]?.getD 13

private theorem thetaLegal (k : Kind) : (thetaNetwork k).legal (thetaTaxa k) := by
  unfold Network.legal
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨thetaOrder, ?_⟩, ?_⟩
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · intro a _ b _ h
    exact h
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide

private theorem thetaLevel (k : Kind) : (thetaNetwork k).levelAtMost 2 := by
  intro B hb _ _
  apply le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hb))
  fin_cases k <;> decide

private theorem thetaChildOne : TreeChild (thetaNetwork 1) := by
  unfold TreeChild
  decide

private theorem thetaChildTwo : TreeChild (thetaNetwork 2) := by
  unfold TreeChild
  decide

private def thetaTimes (v : Nat) : Nat :=
  ([0,1,2,2,3,4,4,3,4,2,4,3,4] : List Nat)[v]?.getD 4

private theorem thetaTemporal : Temporal (thetaNetwork 2) := by
  exact ⟨thetaTimes, by decide⟩

private def noShortcutCut (edge : Nat × Nat) : Taxa :=
  match edge with
  | (0,1) => {0,2,4,6,7,8,9,10}
  | (0,9) => {0,1,2,3,4,5,6,7,8,11,12}
  | (9,2) => {9,10}
  | (9,10) => {9,2,4,6,7,8}
  | (1,3) => {1,4,6,11,12}
  | (1,11) => {1,2,3,4,5,6,7,8}
  | (11,4) => {11,12}
  | (11,12) => {11,4,6}
  | (3,2) => {3,5}
  | (3,5) => {3,2,4,6,7,8}
  | (2,7) => {2}
  | (7,4) => {7,8}
  | (7,8) => {7,4,6}
  | (4,6) => {4}
  | _ => ∅

private theorem thetaNormal : Normal (thetaNetwork 2) := by
  refine ⟨thetaChildTwo, ?_⟩
  let F := (thetaNetwork 2).arcs
  have check : ∀ e ∈ F, e.1 ∈ noShortcutCut e ∧ e.2 ∉ noShortcutCut e ∧
      ∀ f ∈ F.erase e, f.1 ∈ noShortcutCut e → f.2 ∈ noShortcutCut e := by decide +kernel
  intro e he h
  obtain ⟨start, outside, closed⟩ := check e he
  apply outside
  have walk {a b : Nat} (h : reachable (F.erase e) a b) :
      a ∈ noShortcutCut e → b ∈ noShortcutCut e := by
    intro ha
    induction h with
    | refl => exact ha
    | tail _ edge ih => exact closed _ edge ih
  exact walk h start

private def thetaSwitch : Arcs := {(0,1),(1,3),(3,2),(3,5),(2,4),(4,6)}

private theorem thetaBase : BaseTree (thetaNetwork 0) (thetaTaxa 0) := by
  refine ⟨thetaSwitch, by unfold Network.switch; decide, ?_⟩
  intro v hv
  have hv' : v < 7 := Finset.mem_range.mp hv
  interval_cases v
  · exact ⟨5, by decide, ReflTransGen.tail (ReflTransGen.tail (ReflTransGen.single (by decide : (0,1) ∈ thetaSwitch)) (by decide : (1,3) ∈ thetaSwitch)) (by decide : (3,5) ∈ thetaSwitch)⟩
  · exact ⟨5, by decide, ReflTransGen.tail (ReflTransGen.single (by decide : (1,3) ∈ thetaSwitch)) (by decide : (3,5) ∈ thetaSwitch)⟩
  · exact ⟨6, by decide, ReflTransGen.tail (ReflTransGen.single (by decide : (2,4) ∈ thetaSwitch)) (by decide : (4,6) ∈ thetaSwitch)⟩
  · exact ⟨5, by decide, ReflTransGen.single (by decide : (3,5) ∈ thetaSwitch)⟩
  · exact ⟨6, by decide, ReflTransGen.single (by decide : (4,6) ∈ thetaSwitch)⟩
  · exact ⟨5, by decide, ReflTransGen.refl⟩
  · exact ⟨6, by decide, ReflTransGen.refl⟩

private def outerNeighbors (G : Nat → Nat → Prop) [DecidableRel G] (rim S : Taxa) : Taxa :=
  rim.filter (fun v => v ∉ S ∧ ∃ u ∈ S, G u v)

private theorem blocked_walk {G : Nat → Nat → Prop} {S C : Taxa}
    (cut : ∀ a ∈ S, a ∈ C → ∀ b ∈ S, b ∉ C → ¬ G a b)
    {a b : Nat} (walk : ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ G u v) a b)
    (inside : a ∈ C) : b ∈ C := by
  induction walk with
  | refl => exact inside
  | tail _ edge ih =>
    by_contra outside
    exact cut _ edge.1 ih _ edge.2.1 outside edge.2.2

private theorem boundary_of_connected {G : Nat → Nat → Prop} [DecidableRel G] {rim S : Taxa}
    (cert : (outerNeighbors G rim S).card ≤ 2 ∨
      ∃ cut ∈ rim.powerset, (S ∩ cut).Nonempty ∧ (S \ cut).Nonempty ∧
      ∀ a ∈ S, a ∈ cut → ∀ b ∈ S, b ∉ cut → ¬ G a b)
    (conn : connectedOn G S) : (outerNeighbors G rim S).card ≤ 2 := by
  obtain h | ⟨cut, _, ⟨a, ha⟩, ⟨b, hb⟩, hc⟩ := cert
  · exact h
  · obtain ⟨haS, haC⟩ := mem_inter.mp ha
    obtain ⟨hbS, hbC⟩ := mem_sdiff.mp hb
    exact (hbC (blocked_walk hc (conn a haS b hbS) haC)).elim

private theorem no_minor_with_rim
    (G H : Nat → Nat → Prop) [DecidableRel G] (rim : Taxa) (center n : Nat)
    (boundary : ∀ S ⊆ rim, connectedOn G S → (outerNeighbors G rim S).card ≤ 2)
    (remain : ∀ removed ⊆ range n, removed.card ≤ 1 →
      ∃ i ∈ range n, i ∉ removed ∧
      ∃ J ⊆ range n, 3 ≤ J.card ∧ ∀ j ∈ J, j ∉ removed ∧ i ≠ j ∧ H i j) :
    ¬ HasMinor G (insert center rim) n H := by
  classical
  rintro ⟨branch, hBranch, apart, hadj⟩
  let removed := (range n).filter (fun i => center ∈ branch i)
  have removed_le_one : removed.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := mem_filter.mp hi
    have hj' := mem_filter.mp hj
    by_contra different
    exact Finset.disjoint_left.mp (apart i (mem_range.mp hi'.1)
      j (mem_range.mp hj'.1) different) hi'.2 hj'.2
  obtain ⟨i, hi, hir, J, hJ, hcard, hproperty⟩ := remain removed (filter_subset _ _) removed_le_one
  have on_rim (j : Nat) (hj : j ∈ range n) (hjr : j ∉ removed) : branch j ⊆ rim := by
    intro u hu
    have present := (hBranch j (mem_range.mp hj)).2.1 hu
    refine (mem_insert.mp present).resolve_left ?_
    intro eu
    subst u
    exact hjr (mem_filter.mpr ⟨hj, hu⟩)
  have capacity := boundary (branch i) (on_rim i hi hir) (hBranch i (mem_range.mp hi)).2.2
  have witness (j : Nat) (hj : j ∈ J) :
      ∃ v ∈ branch j, v ∈ outerNeighbors G rim (branch i) := by
    obtain ⟨joint, different, relation⟩ := hproperty j hj
    obtain ⟨u, hu, v, hv, huv⟩ := hadj i (mem_range.mp hi) j (mem_range.mp (hJ hj)) relation
    refine ⟨v, hv, mem_filter.mpr ⟨on_rim j (hJ hj) joint hv, ?_⟩⟩
    exact ⟨fun h => Finset.disjoint_left.mp (apart i (mem_range.mp hi) j
      (mem_range.mp (hJ hj)) different) h hv, ⟨u, hu, huv⟩⟩
  let point (j : Nat) := if hj : j ∈ J then (witness j hj).choose else center
  have chosen (j : Nat) (hj : j ∈ J) :
      point j ∈ branch j ∧ point j ∈ outerNeighbors G rim (branch i) := by
    simpa only [point, dite_eq_left hj] using (witness j hj).choose_spec
  have hbound : J.card ≤ (outerNeighbors G rim (branch i)).card := by
    apply Finset.card_le_card_of_injOn point
    · intro j hj
      exact (chosen j hj).2
    · intro j hj j' hj' eq
      by_contra different
      exact Finset.disjoint_left.mp
        (apart j (mem_range.mp (hJ hj)) j' (mem_range.mp (hJ hj')) different)
        (chosen j hj).1 (eq ▸ (chosen j' hj').1)
  omega

private def cutCertificate (G : Nat → Nat → Prop) [DecidableRel G] (rim S : Taxa) : Prop :=
  (outerNeighbors G rim S).card ≤ 2 ∨
    ∃ cut ∈ rim.powerset, (S ∩ cut).Nonempty ∧ (S \ cut).Nonempty ∧
      ∀ a ∈ S, a ∈ cut → ∀ b ∈ S, b ∉ cut → ¬ G a b

private instance cutDecision (G : Nat → Nat → Prop) [DecidableRel G] (rim S : Taxa) :
    Decidable (cutCertificate G rim S) := by
  unfold cutCertificate
  infer_instance

private def remainCertificate (n : Nat) (H : Nat → Nat → Prop) (removed : Taxa) : Prop :=
  removed.card ≤ 1 → ∃ i ∈ range n, i ∉ removed ∧ ∃ J ∈ (range n).powerset,
    3 ≤ J.card ∧ ∀ j ∈ J, j ∉ removed ∧ i ≠ j ∧ H i j

private instance remainDecision (n : Nat) (H : Nat → Nat → Prop) [DecidableRel H] (removed : Taxa) :
    Decidable (remainCertificate n H removed) := by
  unfold remainCertificate
  infer_instance

private theorem planar_with_rim (G : Nat → Nat → Prop) [DecidableRel G]
    (rim : Taxa) (center : Nat)
    (cert : ∀ S ∈ rim.powerset, cutCertificate G rim S) : Planar G (insert center rim) := by
  have bound : ∀ S ⊆ rim, connectedOn G S → (outerNeighbors G rim S).card ≤ 2 :=
    fun S sub conn => boundary_of_connected (cert S (mem_powerset.mpr sub)) conn
  have five : ∀ S ∈ (range 5).powerset, remainCertificate 5 (fun i j => i ≠ j) S := by decide +kernel
  have six : ∀ S ∈ (range 6).powerset,
      remainCertificate 6 (fun i j => (i < 3 ∧ 3 ≤ j) ∨ (j < 3 ∧ 3 ≤ i)) S := by decide +kernel
  refine ⟨no_minor_with_rim G _ rim center 5 bound ?_,
    no_minor_with_rim G _ rim center 6 bound ?_⟩
  · intro S sub hs
    obtain ⟨i, hi, hr, J, hJ, hc, hn⟩ := five S (mem_powerset.mpr sub) hs
    exact ⟨i, hi, hr, J, mem_powerset.mp hJ, hc, hn⟩
  · intro S sub hs
    obtain ⟨i, hi, hr, J, hJ, hc, hn⟩ := six S (mem_powerset.mpr sub) hs
    exact ⟨i, hi, hr, J, mem_powerset.mp hJ, hc, hn⟩

private def arcsRel (F : Arcs) (u v : Nat) : Prop := (u,v) ∈ F
private instance arcsRelDecidable (F : Arcs) : DecidableRel (arcsRel F) := by
  intro u v
  unfold arcsRel
  infer_instance

private def neighborsAt (F : Arcs) (z : Nat) : Taxa :=
  (F.filter fun e => e.1 = z).image Prod.snd

private theorem mem_neighborsAt {F : Arcs} {u z : Nat} :
    u ∈ neighborsAt F z ↔ arcsRel F z u := by
  constructor
  · intro hu
    obtain ⟨⟨a,b⟩, hm, rfl⟩ := mem_image.mp hu
    obtain ⟨hf, rfl⟩ := mem_filter.mp hm
    exact hf
  · intro hu
    exact mem_image.mpr ⟨(z,u), mem_filter.mpr ⟨hu,rfl⟩, rfl⟩

private def strippedEdges (F : Arcs) (z : Nat) : Arcs :=
  F.filter (fun e => e.1 ≠ z ∧ e.2 ≠ z)

private def suppressEdges (F : Arcs) (z : Nat) : Arcs :=
  strippedEdges F z ∪
  ((neighborsAt F z ×ˢ neighborsAt F z).filter fun e => e.1 ≠ e.2)

private theorem reverse_suppression (F : Arcs) (V : Taxa) (z : Nat)
    (sym : ∀ e ∈ F, (e.2,e.1) ∈ F)
    (noLoop : (z,z) ∉ F) (small : (neighborsAt F z).card ≤ 2)
    (reduced : Planar (arcsRel (suppressEdges F z)) (V.erase z)) :
    Planar (arcsRel F) V := by
  let A := neighborsAt F z
  let E := arcsRel (strippedEdges F z)
  have hzA : z ∉ A := fun h => noLoop (mem_neighborsAt.mp h)
  have hrow (u : Nat) : ¬ E z u := fun h => (mem_filter.mp h).2.1 rfl
  have hcol (u : Nat) : ¬ E u z := fun h => (mem_filter.mp h).2.2 rfl
  have mono (a b : Nat) : E a b → arcsRel (suppressEdges F z) a b :=
    fun h => mem_union_left _ h
  have adjacent (a : Nat) (ha : a ∈ A) (b : Nat) (hb : b ∈ A) (diff : a ≠ b) :
      arcsRel (suppressEdges F z) a b :=
    mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,diff⟩)
  have infl := planar_degree_two_extension hzA hrow hcol mono adjacent small reduced
  refine planar_of_subgraph ?_ ?_ infl
  · intro u hu
    by_cases same : u = z
    · simp [same]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨same,hu⟩)
  · intro a b hab
    by_cases ha : a = z
    · exact Or.inr (Or.inl ⟨ha, mem_neighborsAt.mpr (ha ▸ hab)⟩)
    · by_cases hb : b = z
      · have hz : (a,z) ∈ F := by simpa [arcsRel, hb] using hab
        exact Or.inr (Or.inr ⟨hb, mem_neighborsAt.mpr (sym (a,z) hz)⟩)
      · exact Or.inl (mem_filter.mpr ⟨hab,ha,hb⟩)

private def symEdges (F : Arcs) : Arcs :=
  F ∪ F.image (fun e => (e.2,e.1))

private theorem arcsRel_symEdges {F : Arcs} {a b : Nat} :
    arcsRel (symEdges F) a b ↔ (a,b) ∈ F ∨ (b,a) ∈ F := by
  change (a,b) ∈ F ∪ F.image (fun e => (e.2,e.1)) ↔ _
  have swapped : (a,b) ∈ F.image (fun e => (e.2,e.1)) ↔ (b,a) ∈ F := by
    constructor
    · intro h
      obtain ⟨⟨i,j⟩,he,eq⟩ := Finset.mem_image.mp h
      have hi : j = a := congrArg Prod.fst eq
      have hj : i = b := congrArg Prod.snd eq
      simpa [hi,hj] using he
    · intro h
      exact mem_image.mpr ⟨(b,a),h,rfl⟩
  rw [mem_union, swapped]

private def fanEdges (k : Kind) : Arcs :=
  symEdges (thetaArcs k ∪ (thetaTaxa k).image (fun x => (0,x)))

private theorem arcsRel_fanEdges (k : Kind) (a b : Nat) :
    arcsRel (fanEdges k) a b ↔ rel (thetaNetwork k) a b ∨
      (a = 0 ∧ b ∈ thetaTaxa k) ∨ (b = 0 ∧ a ∈ thetaTaxa k) := by
  have h (u v : Nat) : (u,v) ∈ (thetaTaxa k).image (fun x => (0,x)) ↔ u = 0 ∧ v ∈ thetaTaxa k := by
    constructor
    · intro hm
      obtain ⟨x,hx,eq⟩ := mem_image.mp hm
      have he : 0 = u := congrArg Prod.fst eq
      have hxv : x = v := congrArg Prod.snd eq
      exact ⟨he.symm, hxv ▸ hx⟩
    · rintro ⟨rfl,hv⟩
      exact mem_image.mpr ⟨v,hv,rfl⟩
  simp only [fanEdges, arcsRel_symEdges, mem_union, h, rel, thetaNetwork]
  tauto

private theorem thetaFan (k : Kind) : FanPlanar (thetaNetwork k) (thetaTaxa k) := by
  have proper : Planar (arcsRel (fanEdges k)) (thetaVertices k) := by
    fin_cases k
    · apply reverse_suppression _ _ 5 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 6 (by decide) (by decide) (by decide)
      change Planar _ (insert 0 ({1,2,3,4} : Taxa))
      apply planar_with_rim
      decide +kernel
    · apply reverse_suppression _ _ 5 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 6 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 8 (by decide) (by decide) (by decide)
      change Planar _ (insert 0 ({1,2,3,4,7} : Taxa))
      apply planar_with_rim
      decide +kernel
    · apply reverse_suppression _ _ 5 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 6 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 8 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 10 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 9 (by decide) (by decide) (by decide)
      apply reverse_suppression _ _ 12 (by decide) (by decide) (by decide)
      change Planar _ (insert 0 ({1,2,3,4,7,11} : Taxa))
      apply planar_with_rim
      decide +kernel
  unfold FanPlanar
  simp only [thetaNetwork, image_id]
  refine planar_of_subgraph (fun _ h => h) ?_ proper
  intro a b hab
  exact (arcsRel_fanEdges k a b).mpr hab

private theorem thetaBad (k : Kind) : Bad (thetaNetwork k) (thetaTaxa k) := by
  refine ⟨thetaLegal k, ?_, thetaFan k, thetaNotTerminal k⟩
  exact planar_of_subgraph (fun _ h => h) (fun _ _ h => Or.inl h) (thetaFan k)

theorem rooted_fan_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 2 ∧ Bad N X ∧ BaseTree N X ∧ N.levelAtMost 2 := by
  exact ⟨thetaNetwork 0, thetaTaxa 0, by decide, thetaBad 0, thetaBase, thetaLevel 0⟩

theorem tree_child_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 3 ∧ Bad N X ∧ TreeChild N ∧ N.levelAtMost 2 := by
  exact ⟨thetaNetwork 1, thetaTaxa 1, by decide, thetaBad 1, thetaChildOne, thetaLevel 1⟩

theorem temporal_normal_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 5 ∧ Bad N X ∧ Normal N ∧ Temporal N ∧
      N.levelAtMost 2 := by
  exact ⟨thetaNetwork 2, thetaTaxa 2, by decide, thetaBad 2, thetaNormal, thetaTemporal, thetaLevel 2⟩

end RootFan
