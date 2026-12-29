module

public import GSH.PortTarget.Slide
public import GSH.Mixed.Geom.EastMarker
public import GSH.EqualEnd.Suffix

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

structure Words (T : Action A M V) (R : Raw A g)
    (t u : Tape A M (Record D M V b Aux) g.d) (k l : Nat) : Prop where
  future : ∀ n : Nat, High.line R.letter (letters t) (k+n:Nat)=
    High.line R.letter (letters u) (l+n:Nat)
  later : ∀ n : Nat, 0<n → Tape.observed T R t (k+n)=Tape.observed T R u (l+n)

namespace Words
variable (h : Words T R t u k l)
include h

theorem symm : Words T R u t l k :=
  ⟨fun n => (h.future n).symm,fun n pos => (h.later n pos).symm⟩

theorem ray (pos : (k:Int)≤d₀) (mark : Compass.ray B R.letter t d₀) :
    Compass.ray B R.letter u (d₀+((l:Int)-k)) := by
  let q := (l:Int)-k
  rw [show d₀+((l:Int)-k)=q+d₀ by omega,Compass.ray,←B.east]
  apply B.future _ _ _ _ mark
  intro i lo _
  unfold High.shift
  have eq := h.future (i-k).toNat
  rw [show ((k+(i-k).toNat:Nat):Int)=i by omega,
    show ((l+(i-k).toNat:Nat):Int)=q+i by unfold q;omega] at eq
  exact eq.symm

theorem next (nx : Next (Compass.ray B R.letter t) k d₁) :
    Next (Compass.ray B R.letter u) l (d₁+((l:Int)-k)) := by
  have := nx.2.1
  refine ⟨h.ray (by omega) nx.1,by omega,?_⟩
  intro i e lo
  have f := h.symm.ray lo e
  have := nx.2.2 _ f (by omega)
  omega

end Words

end LitU

end PortFront
end
end GSH.Mixed.Cold

