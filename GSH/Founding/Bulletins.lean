module

public import GSH.PortLook.Sweep
public import GSH.PortSignal.Survey
public import GSH.Founding.Equipment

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

abbrev Reporting (D : Beacon.Ports U n) (M V : Type) :=
  Bundle D M V (PortSignal.Pulse D M V)

structure Roll (D : Beacon.Ports U n) (A M V Aux : Type) (b d : Nat) where
  cap : AuditCap A M (Record D M V b Aux) d
  form : AnswerKey p M V cap → Incidence.Program A M V D b Aux d →
    Incidence.Program A M V D b Aux d → Reporting D M V

namespace Roll
variable {r : Roll D A M V Aux b g.d}

structure Valid (r : Roll D A M V Aux b g.d) (J : Dispatching F) (E₁ : Ledger F)
    (l : Nat) : Prop where
  cover : Covered J E₁ r.cap
  certified : ∀ e, Bilateral (r.form e)
  permit : Accurate r.cap (PortProbe.Permit E₁ l) r.form bar
  signal : Advanced r.cap (PortSignal.signal E₁ l) r.form eye

theorem exists_valid (J : Dispatching F) (E₁ : Ledger F) (l : Nat) (hv : Listed V) :
    ∃ r, Valid r J E₁ l := by
  obtain ⟨cap,h,_,phi,f,k,v⟩ := pack J E₁ hv l (PortSignal.measured E₁ l hv) (Capsule.still _)
  exact ⟨⟨cap,phi⟩,h,f,k,v⟩

theorem Valid.ready (valid : r.Valid J E₁ l) (hv : Listed V) (h : F.Final) :
    (J.press E₁ r.cap r.form).agenda.Ready length :=
  Edition.verified (J.certified E₁ r.cap r.form valid.cover.fits h valid.certified)
    hv (Content.listed p F.hm hv) (r.cap.small.prod (Start.listed p F.hm hv))
    (bounded D F.hm hv (PortSignal.listed D F.hm hv))

end Roll

end
end GSH.Founding
