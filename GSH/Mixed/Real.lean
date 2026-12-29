module

public import GSH.Mixed.Graft

@[expose] public section

/-!
Receipts choose ordinary origins with actual cache. A hard
assignment chooses a witness of the incoming finite port state.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
abbrev Root (α M D U : Type) (d : Nat) := U ⊕ Geom.Tape α M D d
abbrev Preset (α M D P : Type) (d : Nat) :=
  Fin (3*d+1) → Geom.Kind → D → P → Geom.Tape α M D d
abbrev Task (α M D P U : Type) (d : Nat) :=
  State α M D P (Root α M D U d) d
abbrev TaskSeat (α M D P U K : Type) (d : Nat) :=
  Seat α M D P (Root α M D U d) K d

structure Section (α M D K U : Type) (d : Nat) where
  body : U
  prefixUsed : Geom.Tape α M D d
  reserved : Option (Tape K)

variable {α M D K U V J P : Type} {d : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)
namespace Agenda

def openAt (t : Geom.Tape α M D d) : Root α M D U d → Section α M D K U d
  | .inl u => ⟨u,[],none⟩
  | .inr w =>
    let r := G.round.seat w t
    ⟨r.1.1,r.2,some (G.fresh r.1)⟩

def uncut (s : Section α M D K U d) (t : Geom.Tape α M D d) :=
  (G.poll s.body (s.prefixUsed++t)).page G.times G.table

def load (r : Root α M D U d) (t : Geom.Tape α M D d) :
    Page Nat K (Root α M D U d) V :=
  let z := G.openAt t r
  (G.uncut z t).portion p.L z.reserved Sum.inl z.prefixUsed.length

def real (W : Preset α M D P d) : Rules α M D P (Root α M D U d) Nat K V d where
  limits := p.L
  fresh := fun _ _ => none
  load := G.load
  reset := fun i k z r => .inr (W i k z r)

def opened (s : Task α M D P U d) :=
  G.openAt s.front.bare s.origin

def current (s : TaskSeat α M D P U K d) : Entry p.L K U :=
  let z := G.opened s.state
  (z.body,Register.capture p.L (reserve z.reserved s.tape))

def sound (s : TaskSeat α M D P U K d) :=
  Register.Faithful G.target p.L (reserve (G.opened s.state).reserved s.tape)

def positionAt (s : Task α M D P U d) (x : Nat) :=
  applyAt ((G.opened s).prefixUsed.length+x)

def received : GSH.Pay.Answer K (Root α M D U d) → Entry p.L K U
  | .next (.inl u) a => restart p.L (.next u a)
  | .stop (.inl u) => restart p.L (.stop u)
  | _ => G.seat

def center (s : TaskSeat α M D P U K d) (x : Nat) :=
  G.query (G.current s)
    ((G.opened s.state).prefixUsed++s.state.front.bare.take x)
    (s.state.front.bare.drop x)

def desk (W : Preset α M D P d) :
    Desk (G.real W) (Resume (Geom.Symbol α M D d) (Entry p.L K U)) J where
  init := renew G.seat
  time := G.positionAt
  order := by
    intro s x y e
    exact apply_early.mpr (Nat.add_lt_add_left e _)
  address := by
    intro s i k
    exact (G.uncut (G.opened s) s.front.bare).address p.L (G.opened s).reserved
      Sum.inl (t:=s.front.bare) (G.opened s).prefixUsed.length (fun _ _ => rfl) i k
  fields := G.center
  origin := fun _ _ v => renew (G.received v)

variable {s : Task α M D P U d} {a : Tape K}

theorem read (h : G.sound ⟨s,a⟩) :
    G.fresh (G.current ⟨s,a⟩)=reserve (G.opened s).reserved a :=
  Register.recall _ h

theorem undo (v : GSH.Pay.Answer K U) :
    G.received (v.rename Sum.inl)=restart p.L v := by cases v <;> rfl

theorem current_read (t : Geom.Tape α M D d) (w : Geom.Tape α M D d) :
    G.openAt t (.inr w)=⟨(G.round.seat w t).1.1,(G.round.seat w t).2,
      some (G.fresh (G.round.seat w t).1)⟩ := rfl

end Agenda
end
end GSH.Mixed.Hot

