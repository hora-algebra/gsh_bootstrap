module

public import GSH.Intervals.Pick
public import GSH.Mixed.Geom.Records

@[expose] public section

/-! Read from the true single occurrence when one is
present, even at a passive or shortened interval. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}

def reading (F : Almanac T R s C L Y) (area : Nat) : Reading F (Option (Y × Int)) where
  value := value L area
  regular := fun b q => regular F.ha F.hm F.hd L area b q
  known := by
    intro p K E P S t u i b q r h dep early pos small
    apply stable h.past
    have := dep.margin early pos small h.ok
    have := F.space.facts
    omega

theorem interval (short : L≤80*g.base) (period : U.frame.q.val=q)
    (back : i≤U.start+area) (lo : U.start≤i+b+10*g.d)
    (hi : r≤U.stop+10*g.d) (late : U.stop≤r+20*g.d) (len : i+b+20*g.d<r) :
    (reading F area).value b q t i r =
      some (U.data,U.nominalStart-i+r-U.nominalStop) := by
  have a : Source L area b q t i r U.start U.stop (Basis.erase U.frame) :=
    ⟨⟨by omega,U.left,U.frame,U.rest,U.text,U.ready.shorter short,rfl,rfl,rfl⟩,
      period,back,lo,hi,late,len⟩
  exact a.value_eq

theorem actual {l : Y}
    (text : t=W.project w T o)
    (found : (reading F area).value b q t i r=some (l,x)) :
    ∃ U : Panel W w T t, U.Actual o ∧ U.frame.q.val=q ∧
      i≤U.start+area ∧ U.start≤i+b+10*g.d ∧
      r≤U.stop+10*g.d ∧ U.stop≤r+20*g.d ∧ i+b+20*g.d<r ∧
      l=U.data ∧ x=U.nominalStart-i+r-U.nominalStop := by
  obtain ⟨u,v,B,⟨piece,period,p,h,m,n,len⟩,rfl,eq⟩ := true_source found
  obtain ⟨_,l,f,r',k,_,rfl,rfl,rfl⟩ := piece
  obtain ⟨Z,src,a,_,b',y,w⟩ := Panel.at_out text (finish_here k)
  have e := k.symm.trans Z.text
  rw [w] at e
  obtain ⟨g₀,h₀,y₀⟩ := recover (List.append_cancel_right e)
  subst l
  change f.q.val=q at period
  have x₀ := a
  refine ⟨Z,src,h₀ ▸ period,p,h,by omega,by omega,len,y,?_⟩
  rw [eq,Panel.nominalStart,Panel.nominalStop,x₀]
  change (headAt Z.left:Int)-f.startTrim.val-i+r-(Z.stop+f.endTrim.val:Nat)=_
  rw [y₀,b'];rfl

end
end GSH.Intervals
