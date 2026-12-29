module

public import GSH.Bidding.Positioned

@[expose] public section

/-! Fix one pair of time references. The only missing
comparison is a possible central support, necessarily later
in slot order. Give every such support the central test. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}

def clockAt (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (i : Nat) := (F.line t).clock s.δ i

def catalog (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) : Register t L where
  large := F.opening_size
  zone _ := True
  time := bill F t

structure Axis (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop) (source anchor : Nat) : Prop where
  valid : Tape.WellFormed L t
  site : (F.line t).site source
  first : source≤anchor
  soon : clockAt F t anchor≤clockAt F t source+200*s.δ
  few : Mix.Small miss 20
  center : ∀ a : PortRef A M V D b Aux g.d, a.Known L t → miss a.output →
    source<a.output ∧ bill F t a.output≤clockAt F t source+200*s.δ

def within (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (i k j : Nat) :=
  distance (clockAt F t i) (bill F t j) (k*s.δ)

def aim (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop) (source anchor h i : Nat) :=
  miss i ∨ (i<source ∧ within F t source (short h) i) ∨
    (source<i ∧ within F t anchor (short h) i)

def screen (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop) (source anchor h : Nat) :
    Screen t L where
  old i := i<source ∧ within F t source (spread h) i
  new i := source<i ∧ ¬miss i ∧ within F t anchor (spread h) i
  select x y := aim F t miss source anchor h x ∧ aim F t miss source anchor h y
  order _ _ x y := Nat.lt_trans x.1 y.1

namespace Axis
variable (E : Axis F t miss source anchor)
include E

theorem apart (e : a.Known L t) : a.output≠source := by
  obtain ⟨u,f,v₁,h,_,k,_⟩ := Spot.installed (A:=F.actual _ E.valid) e
  intro x
  have := h.geometry
  exact h.void (i:=source) (by omega) (by have := h.slot_before;omega) E.site

theorem later : clockAt F t source≤clockAt F t anchor := (F.line t).ordered _ E.first

theorem seen (k : (screen F t miss source anchor h).sees j) :
    within F t source (spread h+2000) j := by
  have := E.later
  have := E.soon
  unfold within
  rw [Nat.add_mul]
  rcases k with ⟨_,x⟩|⟨_,_,x⟩ <;> unfold within distance at * <;> omega

theorem shoot (a₀ : a.Known L t) (k : aim F t miss source anchor h a.output) :
    within F t source (Opportunity.radius h) a.output := by
  have := E.later
  have := E.soon
  have cap : Opportunity.radius h=short h+3000 := rfl
  unfold within
  rw [cap,Nat.add_mul]
  rcases k with u|⟨_,x⟩|⟨_,x⟩
  · obtain ⟨lt,c⟩ := E.center a a₀ u
    obtain ⟨p,f,v₁,g₀,_,y,_⟩ := Spot.installed (A:=F.actual _ E.valid) a₀
    have early : source<a.atSlot s := by
      apply Nat.lt_of_not_ge
      intro bad
      unfold PortRef.atSlot at bad
      rw [←y] at bad lt
      have lo : slot s p f≤source := bad
      exact g₀.void (Nat.le_trans (Nat.le_of_lt g₀.slot_before.1) lo)
        (Nat.lt_trans lt g₀.slot_before.2.2) E.site
    have l : clockAt F t source≤bill F t a.output := (F.line t).ordered _ (Nat.le_of_lt early)
    unfold distance
    omega
  · unfold within distance at *
    omega
  unfold within distance at *
  omega

theorem include_target (a₀ : a.Known L t)
    (k : within F t source (short h-1000) a.output) :
    aim F t miss source anchor h a.output := by
  have := E.later
  have := E.soon
  have wide := Nat.mul_le_mul_right s.δ (show short h-1000+200≤short h by unfold short;omega)
  rw [Nat.add_mul] at wide
  apply Or.inr
  rcases Nat.lt_or_gt_of_ne (E.apart a₀) with lt|lt
  · exact .inl ⟨lt,by unfold within distance at *;omega⟩
  exact .inr ⟨lt,by unfold within distance at *;omega⟩

end Axis

end
end GSH.Bidding
