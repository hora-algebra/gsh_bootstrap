module

public import GSH.Mixed.Drafting
public import GSH.Mixed.Compiled

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

abbrev AnswerKey (p : Param) (M V : Type) {A : Type} (Q : Capsule A) :=
  Hot.Entry p.L (Content p M V) (Publication p M V Q)

namespace Dispatching
variable (J : Dispatching F) (E : Ledger F) (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    {X : Type} (phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X)

def pages (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V) :=
  (E.gate u.past (headAt w) (E.times.near+E.times.delay) (by omega)).filter w
    ((J.source (m:=E.times.near+E.times.delay) (by have := E.first;omega)).shots w u.ticket)

def press : Edition E (Content p M V) (Publication p M V A) X where
  target := Content.target
  start := (A.read [],Start.first p M V)
  prior u := A.specimen u.1
  held u := u.2.held (headAt (A.specimen u.1))
  shots u := J.pages E (A.specimen u.1) u.2
  author u := F.writer (A.specimen u.1) A
  balance u := J.balance (A.specimen u.1)
  fields := phi

theorem certified (e : F.Supports A) (f : F.Final)
    (ok : ∀ u, Bilateral (phi u)) : (J.press E A phi).Sound where
  final := f
  origin := fun x => e.fits [] x
  next := fun _ t i v o x => F.writer_fits _ A e t i v o x
  causal _ := Screening.causal _ (Source.causal ..)
  stable _ := F.writer_fixed _ _
  settles _ := J.balance_read _
  values := ok

theorem clock (e : F.Supports A) (f : F.Final) (hv : Listed V)
    (ok : ∀ u, Bilateral (phi u)) (hx : Listed X)
    (τ reserve n : Nat) (pos : 0<reserve) :
    ∃ C : (J.press E A phi).agenda.Clock L τ reserve, n<C.budget.m :=
  Edition.finite_clock (J.certified E A phi e f ok) hv (Content.listed p F.hm hv)
    (A.small.prod (Start.listed p F.hm hv)) hx τ reserve n pos

end Dispatching
end
end GSH.Mixed.Cold

