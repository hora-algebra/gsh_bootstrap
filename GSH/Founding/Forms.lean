module

public import GSH.Founding.Place

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Fixture Incidence Hot
variable {e : Fixture.Line C a} {k : Fixture.First e} {P : Area k} {length h : Nat}
    {Z : Type} {b c reserve : Nat} {k₁ : Fixture.First e} {r₁ : Fixture.Level k₁}
    {N : r₁.System Z c} {P₁ : Area k₁}
namespace Place
variable (box : Place μ clock P length) (h : Nat) (r : Paper k)

def staff : Dispatching box.initial :=
  earlyTeam box.initial e.early (fun v => v.extra.1) (gauge μ L) (horizon e)
    (e.west box.long) box.laws p.L.k

abbrev bills := box.staff.ledgerAt L clock.coarse h

def agenda : Hot.Agenda T p (Letters k) (Content p M V)
    (Publication p M V r.cap) (Reporting D M V) e.early.d.toNat :=
  (box.staff.press (box.bills h) r.cap r.form).agenda

def Approved := r.Valid box.staff (box.bills h) h

theorem select : ∃ r : Paper k, box.Approved h r :=
  Roll.exists_valid box.staff (box.bills h) h box.hv

theorem ready (v : box.Approved h r) : (box.agenda h r).Ready length :=
  Roll.Valid.ready v box.hv (fun _ => rfl)

variable (P₁ : Area k₁) (N : r₁.System Z c) (reserve : Nat)

abbrev crew :=
  Bridging.team (box.actual P₁ N reserve) (r₁.circuit N) (fun x => x.extra.1)
    (gauge μ L) (e.west box.long) box.laws p.L.k

abbrev day := (box.crew P₁ N reserve).ledgerAt L clock.coarse h

theorem compatible (v : box.Approved h r) :
    Roll.Valid (F:=box.actual P₁ N reserve) r (box.crew P₁ N reserve) (box.day h P₁ N reserve) h :=
  still_valid (box.actual P₁ N reserve) e.early (fun x => x.extra.1)
    (gauge μ L) (horizon e) (e.west box.long) box.laws p.L.k clock.coarse h r (span e) v

theorem same :
    box.agenda h r =
      ((box.crew P₁ N reserve).press (box.day h P₁ N reserve) r.cap r.form).agenda :=
  unchanged (box.actual P₁ N reserve) e.early (fun x => x.extra.1)
    (gauge μ L) (horizon e) (e.west box.long) box.laws p.L.k clock.coarse h r (span e)

end Place

end
end GSH.Founding
