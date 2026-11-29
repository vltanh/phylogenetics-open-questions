module

public import FixingExtremum.Partition

@[expose] public section

/-! Adding a new vertex to every missing edge raises the uniformity by one
and preserves the deficit, stability and the absence of a complete cut. -/
namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

def cone (v : α) (D : Finset (Finset α)) := D.image (insert v)

theorem cone_uniform {U : Finset α} {D : Finset (Finset α)} {k : ℕ} {v : α}
    (h : Uniform k U D) (fresh : v ∉ U) : Uniform (k+1) (insert v U) (cone v D) := by
  intro F hF
  obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hF
  have old := h H hH
  have vz : v ∉ H := fun hv => fresh (old.1 hv)
  exact ⟨Finset.insert_subset_insert _ old.1, by simp [vz, old.2]⟩

theorem cone_card {U : Finset α} {D : Finset (Finset α)} {k : ℕ} {v : α}
    (h : Uniform k U D) (fresh : v ∉ U) : (cone v D).card = D.card := by
  apply Finset.card_image_of_injOn
  intro F hf G hg eq
  have := congrArg (fun K : Finset α => K.erase v) eq
  simpa only [Finset.erase_insert (show v ∉ F from fun hv => fresh ((h F hf).1 hv)),
    Finset.erase_insert (show v ∉ G from fun hv => fresh ((h G hg).1 hv))] using this

theorem cone_stable {U : Finset α} {D : Finset (Finset α)} {v : α}
    (stable : Stable U D) (old : ∀ H ∈ D, v ∉ H) : Stable (insert v U) (cone v D) := by
  intro F hF y hy yn
  obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨yv,yh⟩ : y ≠ v ∧ y ∉ H := by simpa using yn
  obtain ⟨x,hx,swap⟩ := stable H hH y ((Finset.mem_insert.mp hy).resolve_left yv) yh
  have xv : x ≠ v := fun e => old _ hH (e ▸ hx)
  refine ⟨x,Finset.mem_insert_of_mem hx, Finset.mem_image.mpr ⟨_,swap,?_⟩⟩
  simp [Finset.erase_insert_of_ne xv.symm, Finset.insert_comm v y]

/-- A fresh cone element cannot create a complete cut. Either its block has
another representative, or deleting its singleton block leaves an old cut. -/
theorem cone_noCut {U : Finset α} {D : Finset (Finset α)} {k : ℕ} {v : α}
    (uniform : Uniform k U D) (fresh : v ∉ U) (cut : NoCut k U D) :
    NoCut (k+1) (insert v U) (cone v D) := by
  classical
  intro P part
  obtain ⟨B,hB,vB⟩ := part.2.2.2.2 v (Finset.mem_insert_self ..)
  let Q := P.erase B
  have sep : ∀ W ∈ Q, Disjoint B W := fun W hw => part.2.2.2.1 B hB W
    (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm
  have restored : insert B Q = P := Finset.insert_erase hB
  by_cases has : ∃ x ∈ B, x ≠ v
  · obtain ⟨x,hx,xv⟩ := has
    have pos : (sections Q).Nonempty := by
      rw [← Finset.card_pos,card_sections]
      · exact Finset.prod_pos (fun W hw =>
          Finset.card_pos.mpr (part.2.1 _ (Finset.mem_of_mem_erase hw)))
      · exact fun W hw Z hz => part.2.2.2.1 _ (Finset.mem_of_mem_erase hw) _ (Finset.mem_of_mem_erase hz)
    obtain ⟨t,ht⟩ := pos
    have vt := Finset.disjoint_left.mp (transversal_avoids sep (mem_sections.mp ht)) vB
    refine ⟨insert x t, restored ▸ (transversal_cons sep).2 ⟨x,hx,t,ht,rfl⟩,?_⟩
    intro h
    obtain ⟨s,_,eq⟩ := Finset.mem_image.mp h
    have : v ∈ insert x t := eq ▸ Finset.mem_insert_self v s
    simp [xv.symm,vt] at this
  · have singleton : B = {v} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => by_contra fun ne => has ⟨x,hx,ne⟩,fun eq => eq ▸ vB⟩
    have reduced : IsPartition k U Q := by
      refine ⟨?_,fun W hw => part.2.1 W (Finset.mem_of_mem_erase hw),?_,?_,?_⟩
      · have hq : Q.card + 1 = P.card := Finset.card_erase_add_one hB
        have h := part.1
        omega
      · intro W hw x hx
        have xu := part.2.2.1 W (Finset.mem_of_mem_erase hw) hx
        exact (Finset.mem_insert.mp xu).resolve_left fun eq =>
          Finset.disjoint_left.mp (sep W hw) (eq ▸ vB) hx
      · exact fun W hw Z hz => part.2.2.2.1 W (Finset.mem_of_mem_erase hw) Z (Finset.mem_of_mem_erase hz)
      · intro x hx
        obtain ⟨W,hw,xw⟩ := part.2.2.2.2 x (Finset.mem_insert_of_mem hx)
        have wb : W ≠ B := fun eq => by
          have h := eq ▸ xw
          have xv : x = v := Finset.mem_singleton.mp (singleton ▸ h)
          exact fresh (xv ▸ hx)
        exact ⟨W,Finset.mem_erase.mpr ⟨wb,hw⟩,xw⟩
    obtain ⟨F,tr,bad⟩ := cut _ reduced
    have vf := Finset.disjoint_left.mp (transversal_avoids sep tr) vB
    refine ⟨insert v F, restored ▸ (transversal_cons sep).2 ⟨v,vB,F,mem_sections.mpr tr,rfl⟩,?_⟩
    intro h
    obtain ⟨H,hH,eq⟩ := Finset.mem_image.mp h
    have vh : v ∉ H := fun h => fresh ((uniform H hH).1 h)
    have same := congrArg (fun s : Finset α => s.erase v) eq
    simp only [Finset.erase_insert vh,Finset.erase_insert vf] at same
    exact bad (same ▸ hH)

/-- Add a disjoint finite set of common vertices. The uniformity grows
by the number of such vertices and the number of missing sets is unchanged. -/
theorem cone_iterate {U : Finset α} {D : Finset (Finset α)} {k : Nat}
    (uniform : Uniform k U D) (stable : Stable U D) (noCut : NoCut k U D)
    (nonempty : D.Nonempty) (N : Finset α) (apart : Disjoint N U) :
    ∃ H : Finset (Finset α), Uniform (k+N.card) (U ∪ N) H ∧ Stable (U ∪ N) H ∧
      NoCut (k+N.card) (U ∪ N) H ∧ H.Nonempty ∧ H.card = D.card := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨D,by simpa,by simpa,by simpa,nonempty,rfl⟩
  | @insert v N vn ih =>
    obtain ⟨vu, dis⟩ := Finset.disjoint_insert_left.mp apart
    obtain ⟨E,eu,es,ec,en,em⟩ := ih dis
    have fresh : v ∉ U ∪ N := by simp [vu,vn]
    have grow : U ∪ insert v N = insert v (U ∪ N) := by ext x; simp
    have next : k + (insert v N).card = (k+N.card)+1 := by simp [vn,Nat.add_assoc]
    rw [grow,next]
    obtain ⟨F,hF⟩ := en
    exact ⟨cone v E,cone_uniform eu fresh,cone_stable es (fun H hH vh => fresh ((eu _ hH).1 vh)),
      cone_noCut eu fresh ec, ⟨_,Finset.mem_image.mpr ⟨F,hF,rfl⟩⟩, (cone_card eu fresh).trans em⟩

end FixingExtremum
