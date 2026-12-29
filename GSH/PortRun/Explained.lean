module

public import GSH.PortRun.Together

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
  

theorem Roll.Valid.explained (valid : r.Valid J E₁ l)
    (fin : F.Final) (laws : Laws T)
    (hv : Listed V)
    (eq : G₀=(J.press E₁ r.cap r.form).agenda)
    (read : (G₀.queries length).Reader) (ask : Wake.Request read P) :
    HighGate.Interprets J E₁ read (Wake.port length read ask).gate := by
  subst G₀
  exact HighGate.interprets read ask (Agenda.verified _ (valid.ready hv fin)) valid.cover laws

end
end GSH.Founding

