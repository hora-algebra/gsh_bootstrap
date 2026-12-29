module

public import GSH.Mixed.Promised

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

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}


structure Dossier (α M V D : Type) (d : Nat) (p : Param) where
  past : Journal α M D d
  start : Start p M V
  cache : Stored p M V

abbrev RegisterState (α M V : Type) {p : Param} {U : GSH.Beacon.Tables p}
    {n : Nat} (D₀ : GSH.Beacon.Ports U n) (b : Nat) (Aux : Type) (d : Nat) :=
  Dossier α M V (Record D₀ M V b Aux) d p

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier
variable (S)

def written (A : AuditCap α M (Record D₀ M V b Aux) g.d) :=
  code A S.past S.start S.cache

def initial (α M V D : Type) (d : Nat) (p : Param) : Dossier α M V D d p :=
  ⟨[],Start.first p M V,fun _ => none⟩

def script (t : Incidence.Program α M V D₀ b Aux g.d) := attach S.past t

def first := headAt S.past

def position (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  point S.past t j

def table := Register.reveal Content.target S.cache

def place (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  (S.position t j:Int)%U.total

def span (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  capElapsed (Almanac.permitted L) F.changed p.L.d (S.script t) S.first (S.position t j)

def uncut (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  Pay.Tape.advance (S.span F t j) (F.newer (S.script t) (S.position t j)) S.table

def aperture (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) (d : Mandate p M V) :=
  Pay.Tape.cut (d.mode.width p.L) (S.uncut F t j)

def admitted (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) (d : Mandate p M V) :=
  d.mode.ready p.L (S.span F t j) (S.aperture F t j d)

def install (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) (d : Mandate p M V) :=
  (d.command (S.place t j)).install p.L (S.aperture F t j d)

def carry {X : Type} (a : Pay.Tape X) : Option (Pay.Owner X) → Pay.Tape X
  | none => Pay.Tape.cut 1 a
  | some (.v _ age _) => Pay.Tape.cut (age+1) a
  | some (.h _) => a

def advance (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) (d : Mandate p M V) :
    RegisterState α M V D₀ b Aux g.d :=
  ⟨d.entered F S.past (t.take j) (t.drop j),
    d.next (S.place t j) (S.install F t j d),
    Register.capture p.L (carry (S.aperture F t j d) (S.install F t j d))⟩

def outcome (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) (d : Mandate p M V) :
    Claim p M V A :=
  if d.mode=Pay.Mode.terminalV then
    .stop (A.read (S.advance F t j d).past,d.next (S.place t j) none)
  else .next ((S.advance F t j d).written A).1
    (carry (S.aperture F t j d) (S.install F t j d))

end Dossier
end
end GSH.Mixed.Cold

