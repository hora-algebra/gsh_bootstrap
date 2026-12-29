module

public import GSH.PortSignal.Claims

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

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortSignal

open Beacon PortPack Mix.Residues
variable {x₀ x₁ : Int} {v₀ : D.W.Raw} {j₀ : D.W.Mark} {s₀ : Fin n}

open Dossier Bulletin
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {μ : Start p M V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {get : Y → Header p M V (Pulse D M V)}

theorem grant (cover : Covered J E cap) (decode : Advanced cap (signal E l) phi get)
    (fin : F.Final) (hv : Listed V) (causal : Causal E)
    (wait : Waiting J E u y S x) (clear : seals u=0)
    (arrives : F.RegularArrival (S.script (x++y)) (headAt u))
    (granted : (listAt E l (u++y) (headAt u) S.start.past S.first).left U x₀)
    (shows : ∀ z, (listAt E l (u++y) (headAt u) S.start.past S.first).prior z →
      v₀.sees (x₀-z)) :
    Guard read get (read.C.act u) (x₀-headAt u) v₀ := by
  intro z pos legal v eq
  rw [read.pending_act] at legal
  have earlier := wait.revise fin hv (z':=z) legal clear
  rw [lookedAt cover decode earlier pos] at eq
  obtain rfl := Option.some.inj eq
  apply (queried _).mpr
  rw [show (headAt u:Int)+(x₀-headAt u)=x₀ by omega]
  have common : CommonSite F S.first (S.script (x++y)) (S.script (x++z)) (headAt u) := by
    have w : headAt u=headAt S.past+headAt x := by rw [←wait.place,head_advance,erase_head]
    rw [w]
    exact CommonSite.of_prefix fin wait.arrived.valid earlier.arrived.valid (w ▸ arrives.1.alive)
  have opposite := common.symm
  have same := opposite.same.smooth R.letter
  rw [wait.script] at same
  have alive : Alive (F.line (u++y)) (headAt u) := by
    rw [←wait.script]
    exact arrives.1.alive
  exact supplies fin causal earlier.arrived.valid wait.segment.1
    (Cold.Pending.clear _ _) same (common.arrival arrives (Nat.le_refl _)) alive granted shows

end PortSignal

end
end GSH.Mixed.Cold

