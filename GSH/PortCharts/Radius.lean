module

public import GSH.PortCharts.Lists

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
open Beacon
variable {k₀ i₀ m₀' r₀' : Nat}

theorem close_up (e : close F w m i j) (le : m≤m₀') : close F w m₀' i j := by
  have bigger : radius m≤radius m₀' := by unfold radius;omega
  have := Nat.mul_le_mul_right s.δ bigger
  unfold close distance at *
  omega

theorem West.trim (win : West A₀ E w h r i m₀' δ) (le : m≤m₀') :
    West A₀ E w h r i m δ where
  ok := win.ok
  kept := win.kept
  low _ e f g := win.low _ e f (close_up g le)
  live _ e f g := win.live _ e f (close_up g le)
  settled _ e f g := win.settled _ e f (close_up g le)

theorem offset_scope (m k : Nat) : scope m*k+3000*k=scope (m+3)*k := by
  rw [← Nat.add_mul,show scope m+3000=scope (m+3) by unfold scope;omega]

theorem inner {i j k : Nat} (one : distance i j (3000*s.δ))
    (two : distance j k (scope m*s.δ)) :
    distance i k (scope (m+3)*s.δ) := by
  rw [←offset_scope]
  unfold distance at *
  omega


theorem slide_low (e : low F t m k₀ a)
    (near : distance ((F.line t).clock s.δ k) ((F.line t).clock s.δ k₀) (3000*s.δ)) :
    low F t (m+3) k a := ⟨e.1,inner near e.2⟩

theorem slide_raw (e : raw F t m k₀ j)
    (near : distance ((F.line t).clock s.δ k) ((F.line t).clock s.δ k₀) (3000*s.δ)) :
    raw F t (m+3) k j := ⟨e.1,inner near e.2⟩

theorem margin (p : Param) (l m : Nat) : budget p (l+3) m=budget p l m + 3 := by
  unfold budget
  omega

theorem Prior.prepared (e : Prior E w t r i k (budget p (l+3) E.radius))
    (h : Replacement p) :
    West (listAt E l t k h r) E w h r i (budget p l E.radius) 0 :=
  (e.use h 0).trim (by rw [margin];omega)

end PortPack

end
end GSH.Mixed.Cold

