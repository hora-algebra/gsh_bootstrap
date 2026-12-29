module

public import GSH.Mixed.Geom.Matcher
public import GSH.Mixed.PortSlot

@[expose] public section

/-! A real panel presents precisely the finite code read by
the compiler, and every nonempty reading on a true projection
has a unique such source. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Incidence Cold
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {T : Action α M V}
    {p : PacketSpec.Param} {E : Beacon.Tables p} {n : Nat} {D : Beacon.Ports E n}
    {L b : Nat} {g : RawScale} {R : Raw α g} {K : Control R} {P : Pins K} {w : Word α}
    {t : Tape α M (Record D M V b Aux) g.d}
    {y : Run α → Prior → Record D M V b Aux}
    {U Z : Panel K w T t} {B Q : Group α} {a c n₁ n₂ h x : Nat}
    {u v : PortRef α M V D b Aux g.d}

namespace Panel

def ref (U : Panel K w T t) : PortRef α M V D b Aux g.d :=
  ⟨Basis.erase U.frame,U.start,U.stop⟩

theorem ref_left (U : Panel K w T t) : U.ref.left=U.nominalStart := rfl
theorem ref_right (U : Panel K w T t) : U.ref.right=(U.nominalStop:Int) := by
  change (U.stop:Int)+U.frame.endTrim.val=_
  rw [nominalStop,Int.natCast_add]

theorem ref_kind (U : Panel K w T t) : U.ref.kind=U.frame.kind := rfl
theorem ref_saved (U : Panel K w T t) : U.ref.saved=U.data := rfl
theorem ref_positions (U : Panel K w T t) : U.ref.input=U.start ∧ U.ref.output=U.stop :=
  ⟨rfl,rfl⟩

theorem known (small : L≤80*g.base) (active : U.frame.kind≠.passive) :
    U.ref.Known L t :=
  Spot.here (u:=U.left) (f:=U.frame) (v:=U.rest) ⟨U.text,active,U.ready.shorter small⟩

theorem at_ref (text : t=K.project w T y) (small : L≤80*g.base) (pos : 0<L)
    (k : u.Known L t) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.frame.kind≠.passive ∧ U.ref=u := by
  have yes := k
  obtain ⟨l,f,r,act,lo,hi,eq⟩ := k
  obtain ⟨W,src,e,kf,_,_,_⟩ := at_out text (Tape.finish_here act.1)
  have active : W.frame.kind≠.passive := by rw [←kf];exact act.active
  have name := (known small active).same yes pos (by rw [W.ref_positions.2,←hi,e])
  exact ⟨W,src,active,name⟩

theorem ref_iff (text : t=K.project w T y) (small : L≤80*g.base) (pos : 0<L) :
    u.Known L t ↔ ∃ U : Panel K w T t, U.Actual y ∧ U.frame.kind≠.passive ∧ U.ref=u := by
  refine ⟨at_ref text small pos,?_⟩
  rintro ⟨U,_,act,rfl⟩
  exact known small act

theorem Actual.ref_unique (left : U.Actual y) (right : Z.Actual y)
    (active : U.frame.kind≠.passive) (eq : U.ref=Z.ref) : U=Z := by
  have act : Z.frame.kind≠.passive := by rw [←Z.ref_kind,←eq];exact active
  exact left.unique_stop right active act (congrArg PortRef.output eq)

theorem mate_iff (west : U.ref.Known L t) (east : Z.ref.Known L t) :
    U.ref.Mate Z.ref L t ↔ U.stop≤Z.start ∧ U.Matched Z := by
  constructor
  · rintro ⟨_,_,ord,h⟩
    exact ⟨ord,(matched_iff ord).mpr h⟩
  rintro ⟨ord,h⟩
  exact ⟨west,east,ord,(matched_iff ord).mp h⟩

end Panel
end
end GSH.Mixed.Geom
