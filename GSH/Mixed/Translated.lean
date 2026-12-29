module

public import GSH.Mixed.Command

@[expose] public section

/-!
The relative coordinates of forecasts and the ages of post
claims remain unchanged when an entire continuation translates.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Mixed.PacketSpec GSH.Incidence Hot
open GSH.Pay (Owner Packet Mode Goal)
open scoped Classical
noncomputable section
namespace Transport
variable {M V : Type} {p : Param} {U : Beacon.Tables p} {δ x y : Int}
    {i j k m n : Nat} {d : Mandate p M V}
    {A B : Pay.Tape (Content p M V)}
    {e : Owner (Content p M V)} {u : Start p M V}

theorem shift_eq (a : EqAt U δ x y) (z : Position p) :
    (z.shift (-δ)).shift y=z.shift x := by
  rw [Position.twice U.channel,show -δ+y=y-δ by omega]
  obtain ⟨f,g,h⟩ := orders U
  apply Position.ext
  simp only [Position.shifted U.channel,Forecast.Table.shift,Channels.table]
  rw [Mix.Residues.congr_sub (x:=z.address.single) rfl
    (Mix.Residues.down a f).symm]
  rw [Mix.Residues.congr_sub (x:=z.address.opposite) rfl
    (Mix.Residues.down a g).symm]
  rw [Mix.Residues.congr_sub (x:=z.address.binary) rfl
    (Mix.Residues.down a h).symm]

theorem shift_pos (a : EqAt U δ x y) :
    (Position.ofInt p x).shift (-δ)=Position.ofInt p y := by
  rw [Content.address a]
  apply Position.ext
  rw [Position.shifted U.channel,Position.relative U.channel,
    Forecast.Table.shift_twice,show δ+ -δ=0 by omega]
  have e := Position.relative U.channel y 0
  rw [Int.sub_zero] at e
  exact e.symm

def post (δ : Int) (a : Cached p M V) : Cached p M V := (a.1.shift (-δ),a.2)
def entry (δ : Int) : Content p M V → Content p M V
  | .inl z => .inl (post δ z)
  | .inr z => .inr z

def item (δ : Int) (a : Packet (Content p M V)) :
    Packet (Content p M V) := ⟨a.target,entry δ a.raw⟩

def child (δ : Int) : Owner (Content p M V) → Owner (Content p M V)
  | .h e => .h (item δ e)
  | .v a n g => .v (item δ a) n g

def tape (δ : Int) (A : Pay.Tape (Content p M V)) :
    Pay.Tape (Content p M V) := fun i => (A i).map (item δ)

theorem issued (δ : Int) (z : Content p M V) :
    item δ (Register.emit Content.target z)=Register.emit Content.target (entry δ z) := by
  cases z <;> rfl

end Transport
end
end GSH.Mixed.Cold

