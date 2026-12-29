module

public import GSH.Stages.Produce
public import GSH.Multiple.Both

@[expose] public section

/-!
Synthesis of a local tag from the desired tuple. In particular, the
exclusions are applied before choosing the concrete tag, even when the
filter positions were chosen after all module dimensions were fixed.
-/

set_option autoImplicit false
namespace GSH.Stages.Physical
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {h : Common E δ k}
    {i : Fin s} {D : Type} {d : Domain s δ}
    (a : Physical h i D c d)

    (both : Multiple.Both a.b.G)

theorem dualProduce (z : a.X) (ok : ∀ j, Digit (a.radix j) (z j))
    (e : E i) (u : D) (v : Fin c) (r : Bin s) (q : Answer (Alphabet E k))
    (l : d.Point) (w : Int) (js : List a.J) (short : js.length≤k) :
    ∃ t x y, (a.lab t).1=e ∧ a.aux t=u ∧ a.copy t=v ∧ a.bin t=r ∧
      a.claim t=q ∧ a.loc t=l ∧
      h.cyc.left ⟨i,a.lab t⟩ (a.anchor t) ∧ h.cyc.right ⟨i,a.lab t⟩ (w-a.anchor t) ∧
      omits (Cyclic.read h.cyc w) ⟨i,a.lab t⟩ ∧
      a.L t x ∧ both.verified t (a.pre x) ∧ a.R t y ∧ valSum x y=z ∧ ∀ j ∈ js, ∀ x', a.L t x' → x' j=x j := by
  let ps := js.filterMap a.preIndex
  let fs := js.filterMap a.filterIndex
  have pn : ps.length≤k := Nat.le_trans (List.length_filterMap_le ..) short
  have fn : fs.length≤k := Nat.le_trans (List.length_filterMap_le ..) short
  obtain ⟨b,b₀,np,om,avoid,good⟩ :=
    a.b.choose (a.pre z) ps fs pn fn e (Cyclic.read h.cyc w)
  obtain ⟨j,lo,hi,ll,rr⟩ := h.cyc.full ⟨i,b⟩ w
  let f : Fin h.cyc.m.toNat := ⟨j.toNat,by omega⟩
  let field : Annotation h D c := (u,v,r,f,q)
  obtain ⟨t,x,y,label,data,left,extra,right,eq,fix⟩ :=
    both.prescribed (a.pre z) (fun j => ok (.inr (.inl j))) ps pn b np om
      (fun bad => avoid (.inl bad)) (field,l)
  have attr : a.top t=field := congrArg Prod.fst data
  have loc : a.loc t=l := congrArg Prod.snd data
  have anchor : a.anchor t=j := by simp only [anchor,attr,field,f,Int.toNat_of_nonneg lo]
  have safe : ¬a.b.forbidden ps fs (a.b.G.lab t) := by rw [label]; exact avoid
  obtain ⟨x₁,y₁,g,r₁,eq₁⟩ := Reader.split (b:=a.b) t (a.filt z)
    (fun j => ok (.inr (.inr j)))
  let x' := a.merge (a.initial t) x x₁
  let y' := a.merge (fun j => z (.inl j) - a.initial t j) y y₁
  refine ⟨t,x',y',?_,?_,?_,?_,?_,loc,?_,?_,?_,⟨fun _ => rfl,left,g⟩,extra,
    ⟨?_,right,r₁⟩,?_,?_⟩
  · exact (congrArg Prod.fst label).trans b₀
  · exact congrArg Prod.fst attr
  · exact congrArg (fun t => t.2.1) attr
  · exact congrArg (fun t => t.2.2.1) attr
  · exact congrArg (fun t => t.2.2.2.2) attr
  · rw [anchor,lab,label]; exact ll
  · rw [anchor,lab,label]; exact rr
  · rw [lab,label]; exact good
  · intro i
    change Digit _ (a.initial t i+(z (.inl i)-a.initial t i))
    rw [show a.initial t i+(z (.inl i)-a.initial t i) = z (.inl i) by omega]
    exact ok _
  · funext j
    rcases j with f | j
    · change a.initial t f+(z (.inl f)-a.initial t f)=_
      omega
    · rcases j with j|j
      · exact congrFun eq j
      · exact congrFun eq₁ j
  · rintro (f|(j|j)) hit x'' valid
    · exact valid.1 f
    · exact fix j (List.mem_filterMap.mpr ⟨_,hit,rfl⟩) _ valid.2.1
    · have keep : j∈fs := List.mem_filterMap.mpr ⟨_,hit,rfl⟩
      exact (Reader.safe safe j keep _ valid.2.2).trans (Reader.safe safe j keep _ g).symm

noncomputable def dualIssue : Module h i D c d a.part where
  lab := a.lab
  aux := a.aux
  copy := a.copy
  claim := a.claim
  bin := a.bin
  anchor := a.anchor
  ext := a.loc
  common := .inl .common
  address := .inl .address
  reserved := .inl .reserved
  common_B := rfl
  address_B := rfl
  reserved_B := rfl
  L := fun t x => a.L t x ∧ both.verified t (a.pre x)
  R := a.R
  read := a.read
  veto := a.veto
  lb := fun h => left_bound h.1
  rb := right_bound
  common_L := fun h => h.1.1 _
  address_L := fun h => h.1.1 _
  reserved_L := fun h => h.1.1 _
  agree := fun h => agree h.1
  stable := fun x y g => (one_view x.1 g).trans (one_view y.1 g).symm
  active := fun n x y g e => active n x.1 y g e
  only_right := fun {_ _ z _ _} y g e =>
    Reader.only_right y.2.2 g (fun j => e (.inr (.inr j))) (a.b.G.read (a.pre z))
  only_left := fun {_ _ _ z _ _ _} x y g e =>
    Reader.only_left x.1.2.2 y g (fun j => e (.inr (.inr j))) (a.b.G.read (a.pre z))
  neither := fun {_ _ _ z _ _} n y g e =>
    Reader.neither n y g (fun j => e (.inr (.inr j))) (a.b.G.read (a.pre z))
  exclusions := fun l z => a.b.exclusions l (a.filt z)
  cover := by
    intro z ok e u v r q l w js len
    obtain ⟨t,x,y,lab,data,copy,bin,claim,loc,ll,rr,om,left,checks,right,eq,fix⟩ :=
      a.dualProduce both z ok e u v r q l w js len
    exact ⟨t,x,y,lab,data,copy,bin,claim,loc,ll,rr,om,⟨left,checks⟩,right,eq,
      fun j test x' h => fix _ test x' h.1⟩

end GSH.Stages.Physical

