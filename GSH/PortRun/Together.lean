module

public import GSH.PortRun.Tickets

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

open Geom GSH.Recall GSH.Incidence Hot Bulletin
variable {Aux : Type} {g : RawScale} {R : Raw A g}
    {s : GSH.Sites.Scale} {code : Code A M} {length b l d : Nat}
    {F : Almanac T R s code length (Record D M V b Aux)}
    {J : Dispatching F} {E₁ : Ledger F}


open GSH.Fixture Dossier
variable {r : Roll D A M V Aux b g.d}
    {B : Orbit.Lamp A} {Z : D.E.Coarse B.k} {W : Lens}
    {m : Nat}

variable {P : Type}
    {G₀ : Agenda T p (Record D M V b Aux)
      (Content p M V) (Publication p M V r.cap) (Reporting D M V) g.d}
  
set_option maxHeartbeats 1600000 in
theorem Roll.Valid.ticketed (valid : r.Valid J E₁ l)
    (kit : LowSetup J E₁ W B Z l m)
    (hv : Listed V)
    (eq : G₀=(J.press E₁ r.cap r.form).agenda)
    (read : (G₀.queries length).Reader) (ask : Wake.Request read P) :
    Ticketed J E₁ W B Z l read ask := by
  subst G₀
  have ready := valid.ready hv kit.terms.fin
  have test := Agenda.verified _ ready
  have office : PortRight.Office J E₁ read W B Z l bar :=
    ⟨kit.terms,test,valid.cover,valid.permit⟩
  have supply : PortRight.Supply J E₁ read l m :=
    ⟨kit.sized,kit.limits.op,hv,kit.rates,kit.buffer,kit.fresh,kit.enough,kit.room,
      kit.later,hasV kit.limits.op kit.terms.fin hv test valid.cover kit.ranks kit.lots kit.buffer⟩
  exact ⟨HighGate.interprets read ask test valid.cover kit.limits.op.laws,_,
    office.trades kit.limits,supply.stock valid.cover valid.permit kit.causal⟩

end
end GSH.Founding

