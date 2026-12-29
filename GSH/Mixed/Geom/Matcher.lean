module

public import GSH.Mixed.Geom.MateSlot
public import GSH.Incidence.Mate

@[expose] public section

/-! Identification of the finite mate test with the actual
displacements at both kinds of mixed contact. This adapter takes
the exact small-span iff as input from the age projection. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Incidence
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {T : Action α M V}
    {p : PacketSpec.Param} {E : Beacon.Tables p} {n : Nat} {D : Beacon.Ports E n}
    {b : Nat} {g : RawScale} {R : Raw α g} {K : Control R} {P : Pins K} {w : Word α}
    {t : Tape α M (Record D M V b Aux) g.d}
    {y : Run α → Prior → Record D M V b Aux}
    {U Z : Panel K w T t} {B Q : Group α} {a c n₁ n₂ h x : Nat}

namespace Panel

def Matched (U Z : Panel K w T t) :=
  mate g.d U.frame.kind U.data U.frame.endTrim Z.frame.kind Z.data Z.frame.startTrim
    (min (Z.start-U.stop) (3*g.d+1))

def ExactWest (U : Panel K w T t) (h : Nat) :=
  ∀ i, near U.data.y (3*g.d) i ↔ i=h*U.run.q ∧ i≤3*g.d

def ExactEast (Z : Panel K w T t) (x : Nat) :=
  ∀ i, near Z.data.x (3*g.d) i ↔ i=x*Z.run.q ∧ i≤3*g.d

theorem matched_iff (before : U.stop≤Z.start) :
    U.Matched Z ↔ joined g.d U.frame.kind U.data U.frame.endTrim U.stop
      Z.frame.kind Z.data Z.frame.startTrim Z.start := mate.iff before

theorem Matched.sides (link : U.Matched Z) :
    U.frame.kind≠.passive ∧ Z.frame.kind≠.passive :=
  ⟨(Kind.sides _).mpr (Or.inl link.1),(Kind.sides _).mpr (Or.inr link.2.2.2.1)⟩

theorem Matched.west (link : U.Matched Z) (before : U.stop≤Z.start)
    (west : U.ExactWest h) : Z.nominalStart≤U.fromLeft h := by
  obtain ⟨_,_,_,_,y',x',i,l,_,_,_,_,_⟩ := (matched_iff before).mp link
  have := (west _).mp l
  unfold nominalStart fromLeft nominalStop
  rw [←Int.natCast_mul]
  omega

theorem Matched.east (link : U.Matched Z) (before : U.stop≤Z.start)
    (east : Z.ExactEast x) : Z.fromRight x≤U.nominalStop := by
  obtain ⟨_,_,_,_,y',x',i,_,r,_,_,_,_⟩ := (matched_iff before).mp link
  have := (east _).mp r
  unfold fromRight nominalStart nominalStop
  rw [←Int.natCast_mul]
  omega

theorem Mates.certified (pair : U.Mates Z h x) (west : U.ExactWest h)
    (east : Z.ExactEast x) (left : U.frame.kind.left) (leftOnly : U.frame.kind.right=false)
    (rightOnly : Z.frame.kind.left=false) (right : Z.frame.kind.right) : U.Matched Z := by
  obtain ⟨i,lo,hi,e,f⟩ := pair.crossing
  exact (matched_iff pair.order).mpr ⟨left,leftOnly,rightOnly,right,_,_,i,
    (west _).mpr ⟨rfl,pair.west⟩,(east _).mpr ⟨rfl,pair.east⟩,lo,hi,e,f⟩

end Panel

theorem Group.Pair.certified (pair : Pair K w B Q) (left : U.Actual y) (right : Z.Actual y)
    (e : U.run=B.run) (f : Z.run=Q.run) (west : U.ExactWest B.y)
    (east : Z.ExactEast Q.x) (rightOnly : Z.frame.kind.left=false) : U.Matched Z := by
  have active := (Kind.sides _).mp pair.send.active
  have free := pair.send.free
  unfold Group.Free at free
  apply (pair.mates left right e f).certified west east _ _ rightOnly
  · rw [Z.bits.1,f];exact pair.recv.right
  · rw [U.bits.1,e];simp [free] at active;exact active
  rw [U.bits.1,e];exact free

theorem Group.Sender.reject (send : Sender K w B) (test : RightTest P w c)
    (link : ToHigh K w B c) (guard : CoverRight R w c n₂) (room : c+3*g.d<n₂)
    (safe : QuietRight K w c) (left : U.Actual y) (e : U.run=B.run)
    (right : Z.Actual y) (after : U.stop≤Z.start)
    (west : U.ExactWest B.y) : ¬U.Matched Z := by
  intro matched
  exact Int.not_le.mpr (send.impossible test link guard room safe left e right
    matched.sides.2 after) (matched.west after west)

theorem Group.Receiver.reject (recv : Receiver K w Q) (test : PriorShape P w a)
    (link : ToLow K w a Q) (guard : CoverLeft R w n₁ a) (room : n₁+3*g.d<a)
    (left : U.Actual y) (right : Z.Actual y) (e : Z.run=Q.run) (after : U.stop≤Z.start)
    (east : Z.ExactEast Q.x) : ¬U.Matched Z := by
  intro matched
  exact Int.not_le.mpr (recv.impossible test link guard room left matched.sides.1 right
    e after) (matched.east after east)

end
end GSH.Mixed.Geom
