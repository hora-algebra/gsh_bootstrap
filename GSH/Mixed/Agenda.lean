module

public import GSH.Mixed.Register

@[expose] public section

/-!
An episode parameterization common to the chronological and
finite readings. The validity restriction is a local check of
the current attempt and the syntactic position. All openings
and all pilot readings are left intact.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider
open scoped Classical
noncomputable section
variable {α M D K U V J : Type} {d : Nat} {p : Param} {T : Action α M V}

structure Agenda (T : Action α M V) (p : Param) (D K U J : Type) (d : Nat) where
  times : FrameTimes
  table : Beacon.Tables p
  target : K → Goal
  initial : U
  build : U → Geom.Tape α M D d → Booklet p K U V
  query : Entry p.L K U → Geom.Tape α M D d → Geom.Tape α M D d → J

namespace Agenda
variable (G : Agenda T p D K U J d)

def seat : Entry p.L K U := (G.initial,fun _ => none)

def fresh (q : Entry p.L K U) := Register.reveal G.target q.2

/-- A hard gives its own charge only if it closes this word.
Malformed records cannot grant cache access outside the stated
target class or make an ordinary payment after an output. -/
def poll (u : U) (t : Geom.Tape α M D d) : Booklet p K U V :=
  let B := G.build u t
  { B with
    size := t.length
    request := fun i =>
      { B.request i with
        valid := (B.request i).valid ∧
          (B.page G.times G.table).legal t i ∧
          Register.Immutable G.target (B.request i).order }
    defaultCharge := if Geom.Tape.seals t=0 then T.zero else B.defaultCharge }

theorem placed (u : U) (t : Geom.Tape α M D d) :
    (G.poll u t).Placed G.times G.table t :=
  fun _ h => h.2.1.2.1

theorem clear (u : U) (t : Geom.Tape α M D d) (h : Geom.Tape.seals t=0) :
    (G.poll u t).defaultCharge=T.zero := ite_eq_left h

def focus (q : Entry p.L K U) (t : Geom.Tape α M D d) (b : Nat) :=
  first p.L (G.fresh q) (((G.poll q.1 t).board G.times G.table).focus (applyAt b)).queue

def remedy (B : Booklet p K U V) (i : Nat) (v : GSH.Pay.Answer K U) :
    Cold.Remedy (Entry p.L K U) V :=
  (if (B.request i).order.command.mode=Mode.terminalV then none else some (restart p.L v),
    (B.request i).correction)

def idle (q : Entry p.L K U) (x y : Geom.Tape α M D d) :=
  if y=[] then (G.poll q.1 (x++y)).defaultCharge else T.zero

def output (q : Entry p.L K U) (x y : Geom.Tape α M D d)
    (r : Option (Nat × GSH.Pay.Answer K U)) : Cold.Stroke (Entry p.L K U) J V :=
  match r with
  | none => ⟨none,G.query q x y,G.idle q x y⟩
  | some (i,v) =>
    let a := remedy (G.poll q.1 (x++y)) i v
    ⟨a.1,G.query q x y,a.2⟩

def round : Cold.Round (Geom.Symbol α M D d) (Entry p.L K U) J V where
  start := G.seat
  step q x y := G.output q x y (G.focus q (x++y) x.length)

variable {q : Entry p.L K U} {t : Geom.Tape α M D d} {b i : Nat} {v : GSH.Pay.Answer K U}

theorem payment :
    G.focus q t b=some (i,v) ↔
      (G.poll q.1 t).atPoint G.times G.table i b ∧
      ((G.poll q.1 t).episode G.times G.table).Wins i ∧
      ((G.poll q.1 t).request i).order.run p.L (G.fresh q)=some v := by
  rw [focus,Board.local_iff,Booklet.active]
  rfl

theorem position (h : G.focus q t b=some (i,v)) :
    (0<b ∧ b≤t.length) ∧ i≤b := by
  have a := (G.payment.mp h).1
  obtain ⟨lo,hi,_⟩ := G.placed q.1 t i a.1
  have bh := a.2
  change 0<((G.poll q.1 t).request i).pos at lo
  change ((G.poll q.1 t).request i).pos≤t.length at hi
  exact ⟨by omega,(G.poll _ _).listed _ _ a⟩

theorem carry {u : U} {a : Tape K} (h : G.focus q t b=some (i,.next u a)) :
    Register.Faithful G.target p.L a := by
  obtain ⟨v,_,k⟩ := G.payment.mp h
  exact Register.hands G.target (Register.writes _ _) v.1.2.1.2.2 k

end Agenda
end
end GSH.Mixed.Hot

