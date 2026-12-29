module

public import GSH.PortPack.Direction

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


namespace PortPack

variable {Δ : Int}
open GSH.Beacon

theorem mapped {x y : Future p} (f : ColumnsAt U Δ x y) (δ : Int) :
    ColumnsAt U (Δ+δ) (U.channel.table.offer δ x) y := by
  have eq := congrArg (U.channel.table.offer δ) f
  simp only [GSH.Forecast.Table.offer_twice,Int.zero_add] at eq
  exact (column U δ x).trans eq

theorem origin {x y : Int} (f : EqAt U Δ x y) (δ : Int) :
    EqAt U (Δ+δ) (x-δ) y := by
  rw [EqAt,show y-(Δ+δ)=y-Δ-δ by omega]
  exact Mix.Residues.congr_sub f rfl

theorem Later.use (d : Later E w t i k m Δ) (h : Replacement p) (r : Nat) (δ : Int) :
    East (array E t m k h r δ) E w i m (Δ+δ) where
  ok := d.ok
  low z h' lt u := by
    obtain ⟨z',g,e⟩ := d.low z h' lt u
    have h₀ : EAt U (Δ+δ) (z'.saved.ahead z'.kind (z'.left-δ)) z.ahead := by
      rw [e.kind,e.saved]
      exact (origin e.left δ).ahead _ _
    exact ⟨⟨_,⟨_,g,rfl⟩,h₀⟩,_,.inl ⟨_,g,rfl⟩,mapped e.column _⟩
  live j lt a u := by
    obtain ⟨z,k,e⟩ := d.live j lt a u
    exact ⟨z,k,by dsimp only;omega⟩
  settled j lt a u y := by
    obtain ⟨z,k,e⟩ := d.settled j lt a u y
    exact ⟨_,.inr ⟨_,k,rfl⟩,mapped e _⟩

end PortPack

end
end GSH.Mixed.Cold

