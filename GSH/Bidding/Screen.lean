module

public import GSH.Bidding.Citation

@[expose] public section

/-! Actual raw lists for the two unilateral detectors. Each
side tests its own observations. The two sets of partners are
separated in chronological order. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}

structure Screen (t : Incidence.Program A M V D b Aux g.d) (L : Nat) where
  old : Nat → Prop
  new : Nat → Prop
  select : Nat → Nat → Prop
  order : ∀ i j, old i → new j → i<j

namespace Screen
variable (H : Screen t L)

def backs (r : Beacon.Back p) :=
  ∃ a : PortRef A M V D b Aux g.d, a.Known L t ∧ H.old a.output ∧ a.back=r

def fronts (f : Ahead p) :=
  ∃ a : PortRef A M V D b Aux g.d, a.Known L t ∧ H.new a.output ∧ a.ahead=f

def sees (i : Nat) := H.old i ∨ H.new i

def check (t : Incidence.Program A M V D b Aux g.d) (L : Nat)
    (part : Nat → Prop) (a c : PortRef A M V D b Aux g.d) :=
  ∀ m : PortRef A M V D b Aux g.d, m.Known L t → part m.output →
    (m.output<a.output → U.past (a.item c).goal m.back) ∧
    (c.output<m.output → U.tests (a.item c).goal m.ahead)

def earlier (a c : PortRef A M V D b Aux g.d) := H.old a.output ∧ H.old c.output
def later (a c : PortRef A M V D b Aux g.d) := H.new a.output ∧ H.new c.output
def seam (a c : PortRef A M V D b Aux g.d) := ¬H.earlier a c ∧ ¬H.later a c

def ask (a c : PortRef A M V D b Aux g.d) := RawSlot L t a c ∧ H.select a.output c.output

def onWest (x : D.Item) :=
  ∃ a c, H.ask a c ∧ H.earlier a c ∧ check t L H.old a c ∧ a.item c=x

def onEast (x : D.Item) :=
  ∃ a c, H.ask a c ∧ H.later a c ∧ check t L H.new a c ∧ a.item c=x

def middle := ∃ a c, H.ask a c ∧ H.seam a c ∧ check t L H.sees a c

variable {H}

theorem west (z : H.earlier a c) (ok : check t L H.old a c)
    (next : ∀ f, H.fronts f → U.tests (a.item c).goal f) : check t L H.sees a c := by
  intro m k h
  rcases h with old|new
  · exact ok m k old
  exact ⟨fun e => (Nat.not_lt_of_ge (Nat.le_of_lt (H.order _ _ z.1 new)) e).elim,
    fun _ => next _ ⟨_,k,new,rfl⟩⟩

theorem east (z : H.later a c) (ok : check t L H.new a c)
    (prev : ∀ f, H.backs f → U.past (a.item c).goal f) : check t L H.sees a c := by
  intro m k h
  rcases h with old|new
  · exact ⟨fun _ => prev _ ⟨_,k,old,rfl⟩,
      fun e => (Nat.not_lt_of_ge (Nat.le_of_lt (H.order _ _ old z.2)) e).elim⟩
  exact ok m k new

end Screen
end
end GSH.Bidding
