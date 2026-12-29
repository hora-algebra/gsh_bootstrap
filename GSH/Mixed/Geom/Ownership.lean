module

public import GSH.Mixed.Geom.Records

@[expose] public section

/-! The packet owner used by the finite slot reader is exactly
the one supplied by the physical incidence. -/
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

theorem Panel.Actual.text (h : U.Actual y) : t=K.project w T y := by
  obtain ⟨_,_,atU⟩ := h
  exact atU.project

namespace Group

theorem Pair.matches (pair : Pair K w B Q) (left : U.Actual y) (right : Z.Actual y)
    (e : U.run=B.run) (f : Z.run=Q.run) (west : U.ExactWest B.y)
    (east : Z.ExactEast Q.x) (rightOnly : Z.frame.kind.left=false)
    (small : L≤80*g.base) : U.ref.Mate Z.ref L t := by
  have link := pair.certified left right e f west east rightOnly
  exact (Panel.mate_iff (Panel.known small link.sides.1) (Panel.known small link.sides.2)).mpr
    ⟨(pair.mates left right e f).order,link⟩

theorem Sender.alone (send : Sender K w B) (test : RightTest P w c)
    (link : ToHigh K w B c) (guard : CoverRight R w c n₂) (room : c+3*g.d<n₂)
    (safe : QuietRight K w c) (left : U.Actual y) (e : U.run=B.run)
    (west : U.ExactWest B.y) (small : L≤80*g.base) (pos : 0<L) :
    U.ref.Alone L t := by
  have active : U.frame.kind≠.passive := by rw [U.bits.1,e];exact send.active
  refine ⟨⟨Panel.known small active,?_⟩,?_⟩
  · rintro ⟨v,met⟩
    exact Bool.noConfusion ((show U.ref.kind.right=false by
      rw [U.ref_kind,U.bits.1,e];exact send.free).symm.trans met.roles.2.2.2)
  rintro ⟨v,met⟩
  obtain ⟨Z,right,_,rfl⟩ := Panel.at_ref left.text small pos met.2.1
  have x := (Panel.mate_iff met.1 met.2.1).mp met
  exact send.reject test link guard room safe left e right x.1 west x.2

theorem Receiver.alone (recv : Receiver K w Q) (test : PriorShape P w a)
    (link : ToLow K w a Q) (guard : CoverLeft R w n₁ a) (room : n₁+3*g.d<a)
    (right : Z.Actual y) (e : Z.run=Q.run) (east : Z.ExactEast Q.x)
    (small : L≤80*g.base) (pos : 0<L) : Z.ref.Alone L t := by
  have active : Z.frame.kind≠.passive := by rw [Z.bits.1,e];exact recv.active
  refine ⟨⟨Panel.known small active,?_⟩,?_⟩
  · rintro ⟨u,met⟩
    obtain ⟨U,left,_,rfl⟩ := Panel.at_ref right.text small pos met.1
    have x := (Panel.mate_iff met.1 met.2.1).mp met
    exact recv.reject test link guard room left right e x.1 east x.2
  rintro ⟨u,met⟩
  have rr : Z.ref.kind.right=true := by rw [Z.ref_kind,Z.bits.1,e];exact recv.right
  exact Bool.noConfusion (met.roles.2.1.symm.trans rr)

end Group
end
end GSH.Mixed.Geom
