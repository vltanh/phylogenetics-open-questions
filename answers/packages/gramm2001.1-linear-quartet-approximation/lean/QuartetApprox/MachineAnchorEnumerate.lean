module
public import QuartetApprox.MachineInput
public import QuartetApprox.AnchorTransfer
@[expose] public section
namespace QuartetApprox

def filterAnchor (a : Nat) (queries : List (List Nat)) : List (List Nat) :=
  queries.filterMap (fun q => if a∈q then some (q.erase a) else none)

@[simp] theorem filterAnchor_nil (a : Nat) : filterAnchor a []=[] := rfl
@[simp] theorem filterAnchor_append (a : Nat) (qs rs : List (List Nat)) :
    filterAnchor a (qs++rs)=filterAnchor a qs++filterAnchor a rs := by
  simp only [filterAnchor,List.filterMap_append]

@[simp] theorem filterAnchor_cons (a : Nat) (q : List Nat) (qs : List (List Nat)) :
    filterAnchor a (q::qs)=if a∈q then q.erase a::filterAnchor a qs else filterAnchor a qs := by
  by_cases ha : a∈q <;> simp [filterAnchor,ha]

theorem filterAnchor_map_self (a : Nat) (queries : List (List Nat)) :
    filterAnchor a (queries.map (a::·))=queries := by
  induction queries with
  | nil => rfl
  | cons q qs ih => simpa [filterAnchor] using congrArg (q::·) ih

theorem filterAnchor_map_other (a x : Nat) (hne : a≠x) (queries : List (List Nat)) :
    filterAnchor a (queries.map (x::·))=(filterAnchor a queries).map (x::·) := by
  induction queries with
  | nil => rfl
  | cons q qs ih =>
    have he : (x::q).erase a=x::q.erase a := List.erase_cons_tail (by simp [Ne.symm hne])
    by_cases ha : a∈q <;> simp [hne,ha,he,ih]

theorem filterAnchor_choose_absent (a k : Nat) (xs : List Nat) (ha : a∉xs) :
    filterAnchor a (choose k xs)=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro q hq
  have hnot : a∉q := fun haq => ha (((mem_choose k xs q).mp hq).1.subset haq)
  simp only [hnot,ite_false]

/-- This is an equality of ordered lists, stronger than a query-set
bijection. A sequential quartet stream can therefore produce the rooted
triplet stream in exactly the inputCode order. -/
theorem filterAnchor_choose (a k : Nat) (xs : List Nat) (hnd : xs.Nodup) (ha : a∈xs) :
    filterAnchor a (choose (k+1) xs)=choose k (xs.erase a) := by
  induction xs generalizing k with
  | nil => simp at ha
  | cons x xs ih =>
    have htail := hnd.tail
    by_cases he : a=x
    · subst x
      have habsent := (List.nodup_cons.mp hnd).1
      change filterAnchor a ((choose k xs).map (a::·)++choose (k+1) xs)=_
      rw [filterAnchor_append,filterAnchor_map_self,
        filterAnchor_choose_absent a (k+1) xs habsent]
      simp
    · have hamem : a∈xs := (List.mem_cons.mp ha).resolve_left he
      cases k with
      | zero =>
        have hchoose : choose (0+1) (x::xs)=[x]::choose 1 xs := by simp [choose]
        rw [hchoose,filterAnchor_cons]
        simp only [List.mem_singleton,he,ite_false]
        simpa only [choose] using ih 0 htail hamem
      | succ k =>
        change filterAnchor a ((choose (k+1) xs).map (x::·)++choose (k+2) xs)=_
        rw [filterAnchor_append,filterAnchor_map_other a x he,
          ih k htail hamem,ih (k+1) htail hamem]
        rw [List.erase_cons_tail (by simp [Ne.symm he]) ]
        rfl

theorem anchor_query_stream_order (n a : Nat) (ha : a<n) :
    filterAnchor a (choose 4 (List.range n))=
      (choose 3 (List.range (n-1))).map (List.map (expandAnchor a)) := by
  rw [filterAnchor_choose a 3 _ List.nodup_range (List.mem_range.mpr ha),
    ← expand_range n a ha,choose_map]

def selectedAnchorValues (n a : Nat) (data : Profile) : List (Fin 3) :=
  (choose 4 (List.range n)).filterMap
    (fun quad => if a∈quad then some (decodeAnchor quad a (data quad)) else none)

theorem selectedAnchorValues_order (n a : Nat) (ha : a<n) (data : Profile) :
    selectedAnchorValues n a data=
      (choose 3 (List.range (n-1))).map (normalizedAnchorData a data) := by
  have hs : selectedAnchorValues n a data=
      (filterAnchor a (choose 4 (List.range n))).map (rootedAnchorData a data) := by
    unfold selectedAnchorValues filterAnchor
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro quad hquad
    by_cases haq : a∈quad
    · have he := (anchor_erase_query n a quad hquad haq).2
      simp [haq,rootedAnchorData,he]
    · simp [haq]
  rw [hs,anchor_query_stream_order n a ha,List.map_map]
  rfl

/-- The sequentially filtered and translated source tags, with the new
unary header, are exactly the supplied rooted machine's required input. -/
theorem anchor_prepared_input (n a : Nat) (ha : a<n) (data : Profile) :
    List.replicate (n-1) true++false::tagStream (selectedAnchorValues n a data)=
      inputCode 3 (n-1) (normalizedAnchorData a data) := by
  rw [selectedAnchorValues_order n a ha data,inputCode_tagStream]

end QuartetApprox
