module

public import GSH.Mixed.Geom.RoleSingle
public import GSH.Service.Closed

@[expose] public section

/-! The first hard declaration following a specified boundary
cannot precede any protected soft interval. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}


def SoftZone (L : Nat) (t : Incidence.Program α M V D b Aux d) (x y : Nat) : Prop :=
  ∀ ⦃a : PortRef α M V D b Aux d⦄, a.Known L t → x<a.output → a.output<y →
    a.kind.hard=false

namespace SoftZone

theorem from_past (h : SoftZone L t x y) (p : SamePast t u y) : SoftZone L u x y :=
  fun _ k l r => h (k.from_past p.symm r) l r

theorem first_hard (wf : WellFormed L v) (through₀ : Through (cutSeal v).1) :
    ∃ c : PortRef α M V D b Aux g.d, c.Known L v ∧ c.kind.hard ∧ c.output=headAt (cutSeal v).1 := by
  obtain ⟨s,j,k,z,eq,_,hard⟩ := through₀
  have yes : Finished (cutSeal v).1 (width s) k j z [] := ⟨s,eq,rfl⟩
  obtain ⟨d⟩ := yes.display wf.split.1
  have e := (combined v).symm
  rw [d.eq,List.append_nil] at e
  have old : ActiveFrame L v d.pre d.frame (cutSeal v).2 :=
    ⟨e,by rw [←d.kind];exact Kind.active hard,d.valid⟩
  refine ⟨⟨_,_,_⟩,Spot.here old,?_,?_⟩
  · change d.frame.kind.hard
    rw [←d.kind]
    exact hard
  · change endAt d.pre d.frame=_
    refine Eq.trans ?_ (congrArg headAt d.eq).symm
    rw [List.append_nil,head_advance]
    simp [endAt,headAt]

theorem cut (h : SoftZone L (l++v) (headAt l) y) (wf : WellFormed L v)
    (pos : 0<L) (le : y≤headAt (l++v)) :
    y≤headAt l+headAt (cutSeal v).1 := by
  rcases through_or_clear v with e|e
  · obtain ⟨c,k,hard,out⟩ := first_hard wf e
    have long := (Spot.portion k).1
    let a : PortRef α M V D b Aux g.d := ⟨c.data,headAt l+c.input,headAt l+c.output⟩
    have old : a.Known L (l++v) := Spot.put k l
    apply Nat.le_of_not_gt
    intro lt
    have := h old (by change _<headAt l+c.output;omega)
      (by change headAt l+c.output<_;omega)
    change c.kind.hard=false at this
    simp [hard] at this
  rw [noSeal e]
  rw [head_advance] at le
  exact le

end SoftZone
end
end GSH.Mixed.Cold
