module

public import GSH.PortLamps.Rebase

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
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

namespace LitU
open GSH.Settling
variable {ahead : Dispatch.Out p M V}
    {x' : Incidence.Program A M V D b Aux g.d}
    {f f' : Geom.Frame A M (Record D M V b Aux) g.d}

open GSH.Fixture.Cove

theorem episode (old : LitU F (B:=B) Z A₁ δ cut t)
    (wide : Almanac.Lit W F B Z) (fin : F.Final)
    (small : B.Q≤s.g) (long : 1≤p.L.H)
    (e : EqualEnd.Receipt F J.S t (name x f) ahead)
    (ex : Almanac.ExposedU W (name x f) cut y₀ q₀ r₀ brief)
    (period : q₀=(f.q.val:Int))
    (west : Cove.West (name x f) (name x' f'))
    (pair : Matched L t (x'++f'.emit++v) x x' v f f')
    (history : WellFormed L x')
    (move : δ'=δ+(name x' f').output-(name x f).output)
    (ticket : EqualEnd.Receipt F J.S (x'++f'.emit++(cutSeal v).1) (name x' f') ahead)
    (table : WindowOffer F (x'++f'.emit++(cutSeal v).1)
      (F.uFirst J.S (x'++f'.emit++(cutSeal v).1) (name x' f').output) q ahead post) :
    ∃ j, Almanac.ExposedU W (name x' f') j (W.height brief r₀) q₀ r₀ brief ∧
      LitU F (B:=B) Z A₁ δ' j (x'++f'.emit++(cutSeal v).1) := by
  have fresh := (history.append (WellFormed.emit pair.second.valid)).append pair.wf
  refine old.rebase wide fin small long e ex period west pair fresh move ?_ ticket table
  refine ⟨_,(cutSeal v).2,[],?_,(List.append_nil _).symm,?_⟩
  · rw [List.append_assoc _ (cutSeal v).1,combined]
  exact F.inside ticket.ready.1 (table.charge ticket.ready.1).1.1

end LitU

end PortFront
end
end GSH.Mixed.Cold

