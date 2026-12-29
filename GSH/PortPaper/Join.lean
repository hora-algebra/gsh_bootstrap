module

public import GSH.PortPaper.Use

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


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

structure Closing (J : Dispatching F) (E : Ledger F) (W : Lens)
    (a c : PortRef A M V D b Aux g.d) (l : Nat)
    (u : Incidence.Program A M V D b Aux g.d) (v₀ v₂ : V)
    (S : RegisterState A M V D b Aux g.d)
    (x y : Incidence.Program A M V D b Aux g.d) (i : Nat) : Prop
    extends PortIssue J E S (x++y) a c i where
  text : erase (S.script (x++y))=u
  amount : v₀=S.resume J E x y v₂
  right : c.kind.right
  hard : Laws T → c.kind.hard → 22≤E.times.terminal → Archive.Typed E →
    Almanac.Sufficient W F → v₀=c.gain T
  soft : ∀ {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k} {r q : Nat}
    {m₀ : Mandate p M V} {v₁ : V},
    Request J E S (x++y) a c i r q m₀ v₁ →
    Safety E l (B:=B) Z → Almanac.Lit W F B Z → ReadyV E l (S.script (x++y)) c →
    ∃ j, Posting J E S x y i q j m₀ v₂ v₁

theorem Opened.closing (W : Lens) (e : Opened J E a c l t v₀ S x y i) (right : c.kind.right) :
    Closing J E W a c l t v₀ a.saved.left.claim S x y i where
  toPortIssue := e.toPortIssue
  text := e.text
  amount := e.amount
  right := right
  hard laws h enough typed _ := e.hard laws h enough typed
  soft rq safe _ ready := e.pair rq safe right ready

theorem FreshV.closing (e : FreshV J E W a l t v₀ v₂ S x y i) :
    Closing J E W a a l t v₀ v₂ S x y i where
  toPortIssue := e.toPortIssue
  text := e.text
  amount := e.amount
  right := by obtain ⟨_,_,_,_,_,_,_,ex,_⟩ := e.west;exact ex.angle.2
  hard := e.hard
  soft := fun rq safe wide ready => e.pair rq safe wide ready


end PortFront
end
end GSH.Mixed.Cold

