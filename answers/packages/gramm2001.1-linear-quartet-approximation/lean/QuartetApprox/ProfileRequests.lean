module
public import QuartetApprox.AnchorInput
@[expose] public section
namespace QuartetApprox

def profileRequest (tri : List Nat) (value : Fin 3) : Request Nat :=
  match tri with
  | [a,b,c] => if value=0 then ⟨b,c,a,1⟩ else if value=1 then ⟨a,c,b,1⟩ else ⟨a,b,c,1⟩
  | _ => ⟨0,0,0,0⟩

def completeRequests (n : Nat) (data : Profile) : List (Request Nat) :=
  (choose 3 (List.range n)).map (fun tri => profileRequest tri (data tri))

theorem profileRequest_members (tri : List Nat) (length : tri.length=3) (i : Fin 3) :
    ∀ x∈[(profileRequest tri i).close₁,(profileRequest tri i).close₂,(profileRequest tri i).far], x∈tri := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp length
  fin_cases i <;> simp [profileRequest]

theorem profileRequest_proper (tri : List Nat) (length : tri.length=3)
    (proper : tri.Nodup) (i : Fin 3) :
    [(profileRequest tri i).close₁,(profileRequest tri i).close₂,(profileRequest tri i).far].Nodup := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp length
  have hab : a≠b := by intro h; subst a; simp at proper
  have hac : a≠c := by intro h; subst a; simp at proper
  have hbc : b≠c := by intro h; subst b; simp at proper
  fin_cases i <;> simp [profileRequest,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

theorem completeRequests_proper (n : Nat) (data : Profile) :
    ∀ r∈completeRequests n data, [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈Finset.range n := by
  intro r hr
  obtain ⟨tri,htri,rfl⟩ := List.mem_map.mp hr
  have hs := (mem_choose 3 _ _).mp htri
  refine ⟨profileRequest_proper tri hs.2 (List.nodup_range.sublist hs.1) _,?_⟩
  intro x hx
  exact Finset.mem_range.mpr (List.mem_range.mp (hs.1.subset (profileRequest_members tri hs.2 _ x hx)))

theorem star_profile_loss (a b c : Nat) (proper : [a,b,c].Nodup) (i j : Fin 3) :
    tripleLoss (tripletStar [a,b,c] i) [profileRequest [a,b,c] j]=if i=j then 0 else 1 := by
  have hab : a≠b := by intro h; subst a; simp at proper
  have hac : a≠c := by intro h; subst a; simp at proper
  have hbc : b≠c := by intro h; subst b; simp at proper
  fin_cases i <;> fin_cases j <;>
    simp [tripletStar,profileRequest,threeShape,tripleLoss,summarize,combine,
      hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

theorem tripleLoss_prune_one (A : Finset Nat) (t U : Tree Nat)
    (hp : prune (fun x => decide (x∈A)) t=some U) (r : Request Nat)
    (members : ∀ x∈[r.close₁,r.close₂,r.far], x∈A) : tripleLoss U [r]=tripleLoss t [r] := by
  simp only [tripleLoss_one]
  have hsummary : summarize (queryColor r) U=summarize (queryColor r) t := by
    apply prune_summary _ _ t U _ hp
    intro x _ hkeep
    have hxA : x∉A := by simpa using hkeep
    by_contra hne
    have hmem := (queryColor_nonempty_iff r x).mp hne
    exact hxA (members x (by simpa using hmem))
  rw [hsummary]

/-- The original rooted tag-error objective is exactly the proper unit-weight
request objective used by the source's weighted local solver. -/
theorem profile_request_loss (n : Nat) (data : Profile) (t : Tree Nat)
    (valid : onLabels n t) (tri : List Nat) (htri : tri∈choose 3 (List.range n)) :
    tripleLoss t [profileRequest tri (data tri)]=if tag t tri=data tri then 0 else 1 := by
  have hs := (mem_choose 3 _ _).mp htri
  have proper : tri.Nodup := List.nodup_range.sublist hs.1
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hs.2
  let A : Finset Nat := [a,b,c].toFinset
  have ha : a∈A := by simp [A]
  have hb : b∈A := by simp [A]
  have hc : c∈A := by simp [A]
  have sub : A⊆Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (List.mem_range.mp (hs.1.subset (List.mem_toFinset.mp hx)))
  obtain ⟨U,hp,hclade,hnd⟩ := backbone_restriction n t valid A sub ⟨a,ha⟩
  have hperm : (labels U).Perm [a,b,c] := by
    apply (List.perm_ext_iff_of_nodup hnd proper).mpr
    intro x
    rw [← mem_clade,hclade]
    exact List.mem_toFinset
  obtain ⟨i,htag,hsummary⟩ := three_leaf_star U a b c proper hperm
  have htagT : tag t [a,b,c]=i := by
    change rootTag t a b c=i
    rw [← rootTag_prune A t U hp a b c ha hb hc]
    exact htag
  have hrequest := tripleLoss_prune_one A t U hp (profileRequest [a,b,c] (data [a,b,c])) (by
    intro x hx
    exact List.mem_toFinset.mpr (profileRequest_members [a,b,c] rfl _ x hx))
  rw [← hrequest]
  calc
    _ = tripleLoss (tripletStar [a,b,c] i) [profileRequest [a,b,c] (data [a,b,c])] := by
      simp only [tripleLoss_one,hsummary]
    _ = _ := by rw [star_profile_loss a b c proper i (data [a,b,c]),htagT]

theorem completeRequests_loss (n : Nat) (data : Profile) (t : Tree Nat) (valid : onLabels n t) :
    tripleLoss t (completeRequests n data)=score 3 n data t := by
  have hlist (queries : List (List Nat)) (cover : ∀ tri∈queries, tri∈choose 3 (List.range n)) :
      tripleLoss t (queries.map (fun tri => profileRequest tri (data tri)))=
        (queries.filter (fun tri => tag t tri != data tri)).length := by
    induction queries with
    | nil => simp [tripleLoss]
    | cons tri qs ih =>
      have htail := ih (fun q hq => cover q (List.mem_cons_of_mem tri hq))
      have hhead := profile_request_loss n data t valid tri (cover tri (by simp))
      rw [List.map_cons,show tripleLoss t (profileRequest tri (data tri)::qs.map (fun q => profileRequest q (data q)))=
        tripleLoss t [profileRequest tri (data tri)]+tripleLoss t (qs.map (fun q => profileRequest q (data q))) by simp [tripleLoss],hhead,htail]
      by_cases htag : tag t tri=data tri <;> simp [htag,ne_eq,Nat.add_comm]
  exact hlist _ (fun _ h => h)

end QuartetApprox
