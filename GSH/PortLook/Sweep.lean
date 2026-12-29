module

public import GSH.PortLook.Posting
public import GSH.PortProbe.Survey
public import GSH.Bulletin.Agreement

@[expose] public section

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

abbrev Bundle (D : Beacon.Ports U n) (M V X : Type) :=
  Header p M V (PortProbe.Survey D V × X) × Header p M V (PortProbe.Survey D V × X)

def bar (e : Bundle D M V X) : Header p M V (PortProbe.Survey D V) :=
  (e.1.1,e.1.2.1,e.1.2.2.1)

def eye (e : Bundle D M V X) : Header p M V X :=
  (e.2.1,e.2.2.1,e.2.2.2.2)

theorem bounded (D : Beacon.Ports U n) (hm : Listed M) (hv : Listed V) (hx : Listed X) :
    Listed (Bundle D M V X) := by
  have h := listed p hm hv ((PortProbe.listed D hv).prod hx)
  exact h.prod h

theorem pack (J : Dispatching F) (E : Ledger F) (hv : Listed V) (l : Nat) (arc : Arc f)
    (B : AuditCap A M (Record D M V b Aux) g.d) :
    ∃ cap, Covered J E cap ∧ (∀ ⦃w v⦄, cap.read w=cap.read v → B.View w v) ∧
    ∃ phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
        Incidence.Program A M V D b Aux g.d → Bundle D M V X,
      (∀ e,Bilateral (phi e)) ∧
      Accurate cap (PortProbe.Permit E l) phi bar ∧ Advanced cap f phi eye := by
  have value := (PortProbe.observe E l hv).two arc Prod.mk
  obtain ⟨cap,cover,uses,more⟩ := select J E hv value B
  refine ⟨cap,cover,more,pair (issue cap _),pair_ok (bilateral value cap),?_,?_⟩
  · exact regular (left (appropriate uses))
  · exact advanced (right (appropriate uses))

variable {get : Y → Header p M V (Start p M V → X)}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {fn : Journal A M (Record D M V b Aux) g.d → Nat → Nat → Start p M V → X}

def askAt (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V (Start p M V → X)) (c : read.C.Prefix)
    (y : Incidence.Program A M V D b Aux g.d) :=
  (ask read get c y).map fun e => (e.1,e.2.1,e.2.2 e.1)

theorem lookedAt (cover : Covered J E cap)
    (decode : Advanced cap fn phi get)
    (wait : Dossier.Waiting J E u y S x) (right : y≠[]) :
    askAt read get (read.C.act u) y=
      some (S.start,S.cache,fn (S.script (x++y)) S.first (headAt u) S.start) := by
  rw [askAt,looked cover decode wait right]
  rfl

end Bulletin

end
end GSH.Mixed.Cold

