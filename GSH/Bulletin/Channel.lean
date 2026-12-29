module

public import GSH.Mixed.Impact
public import GSH.Mixed.AtTime

@[expose] public section

/-! A two-mark probe on the paid journal can be included as
an arbitrary field at every unspent episode cut. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

variable {S S₁ : RegisterState A M V D b Aux g.d}
    {cap : AuditCap A M (Record D M V b Aux) g.d}
    {X Y : Type}
namespace Bulletin
variable {f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {w' : Journal A M (Record D M V b Aux) g.d}

abbrev Header (p : Param) (M V X : Type) := Start p M V × Stored p M V × X

theorem listed (p : Param) (hm : Listed M) (hv : Listed V) (hx : Listed X) :
    Listed (Header p M V X) :=
  (Start.listed p hm hv).prod ((Register.listed p.L (Content.listed p hm hv)).prod hx)

def fits (cap : AuditCap A M (Record D M V b Aux) g.d)
    (f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X) :=
  ∀ ⦃w v⦄, cap.read w=cap.read v → ∀ x y,
    f (attach w (x++y)) (headAt w) (headAt w + headAt x)=
    f (attach v (x++y)) (headAt v) (headAt v + headAt x)

def issue (cap : AuditCap A M (Record D M V b Aux) g.d)
    (f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X)
    (e : AnswerKey p M V cap)
    (x y : Incidence.Program A M V D b Aux g.d) : Header p M V X :=
  let w := cap.specimen e.1.1
  (e.1.2,e.2,f (attach w (x++y)) (headAt w) (headAt w+headAt x))

def Accurate (cap : AuditCap A M (Record D M V b Aux) g.d)
    (f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X)
    (phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
        Incidence.Program A M V D b Aux g.d → Y) (get : Y → Header p M V X) :=
  ∀ (S : RegisterState A M V D b Aux g.d) x y,
    get (phi (S.written cap) x y) =
      (S.start,S.cache,f (S.script (x++y)) S.first (S.first+headAt x))

theorem appropriate (ok : fits cap f) : Accurate cap f (issue cap f) id := by
  intro S x y
  exact congrArg (fun z => (S.start,S.cache,z)) (ok (cap.read_specimen S.past) x y)

end Bulletin

end
end GSH.Mixed.Cold

