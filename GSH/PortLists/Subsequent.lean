module

public import GSH.PortLists.Earlier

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


structure Subsequent (A₁ : Solicits p) (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d) (i r : Nat)
    (m₀ : Mandate p M V) (δ : Int) : Prop where
  columns : ∀ z : PortRef A M V D b Aux g.d, z.Open L (erase w) →
    i<z.output → z.output≤r → A₁.New U δ z.column
  visits : m₀.mode≠Pay.Mode.terminalV →
    ∀ j, Attend (F.changed w) j → i<j → j<r →
    block (F.changed w) i+E.times.near<block (F.changed w) j →
    ¬(m₀.aim.general ∧ block (F.changed w) r=block (F.changed w) j) →
    A₁.New U δ (E.voice.column (erase w) j)

namespace Subsequent
variable (post : Subsequent A₁ E w c.output r m₀ δ)
include post

theorem checked (win : ∀ v, A₁.New U δ v → Beacon.Signed U c.row v) :
    Dossier.LaterChecks E w c r m₀ where
  low z k e d := win _ (post.columns z k e d)
  high u j a b e f h := win _ (post.visits u j a b e f h)

theorem closing (right : c.kind.right)
    (give : A₁.Gives (c.right-δ) c.saved.right) :
    Dossier.LaterChecks E w c r m₀ :=
  post.checked (fun _ later => Solicits.low_right right give later)

theorem singleU
    (ex : Almanac.ExposedU W c cut y₀ q₀ r₀ brief)
    (wide : Almanac.Sufficient W F) (east : A₁.right U (cut-δ)) :
    Dossier.LaterChecks E w c r m₀ :=
  post.checked (fun _ later => Solicits.OnRight.wins cut ex wide east later)

end Subsequent


end
end GSH.Mixed.Cold

