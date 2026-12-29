module

public import GSH.PortLamps.Close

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

theorem rebase (old : LitU F (B:=B) Z A₁ δ cut t)
    (wide : Almanac.Lit W F B Z) (fin : F.Final)
    (small : B.Q≤s.g) (long : 1≤p.L.H)
    (e : EqualEnd.Receipt F J.S t (name x f) ahead)
    (ex : Almanac.ExposedU W (name x f) cut y₀ q₀ r₀ brief)
    (period : q₀=((name x f).data.val.q.val:Int))
    (west : Cove.West (name x f) (name x' f'))
    (pair : Matched L t u x x' v f f') (wf : WellFormed L u)
    (move : δ'=δ+(name x' f').output-(name x f).output)
    (past : SamePast u t' q)
    (ticket : EqualEnd.Receipt F J.S t' (name x' f') ahead)
    (table : WindowOffer F t' (F.uFirst J.S t' (name x' f').output) q ahead post) :
    ∃ k, Almanac.ExposedU W (name x' f') k (W.height brief r₀) q₀ r₀ brief ∧
      LitU F (B:=B) Z A₁ δ' k t' := by
  obtain ⟨k,next,ex',_⟩ := shown wide.toSufficient ex west ticket.margin
  obtain ⟨i,ref⟩ := ex.compressed wide.toSufficient
  have prev := ref.1
  have left : (headAt x:Int)<(name x f).saved.atU (name x f).right := e.margin
  have right : (headAt x':Int)<(name x' f').saved.atU (name x' f').right := ticket.margin
  have pos := EqualEnd.shift west
  have loc : i+endAt x' f'=k+endAt x f := by
    change i+(name x' f').output=k+(name x f).output
    omega
  have similar := matchAt (T:=T) (R:=R) pair F.space loc (by omega) (by omega)
  have light := old.compress wide small e.known ex period ref
  have moved := light.translate (δ':=δ') similar (by omega)
  exact ⟨k,ex',moved.clip_to wf fin small long past ticket table next.symm⟩

end LitU

end PortFront
end
end GSH.Mixed.Cold

