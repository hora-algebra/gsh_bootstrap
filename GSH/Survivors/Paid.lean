module

public import GSH.Survivors.Reach

@[expose] public section

/-! The displacement and period claimed by the physical right
are retained at every genuine same-tag crossing. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter

variable {Keys Origins Objects Fields : Type}
variable {I : Inquiry (Geom.Symbol A M (Highlights.Alphabet k s b) e.early.d.toNat) Fields V}
variable {reader : I.Reader} {door : Interface reader k.post}
variable {f : Defaults D M V}
variable {Y₀ : Meter (P.control N reserve letter)}
variable {start : Y → Entrance e.early.d.toNat}
variable {readout : Y → reader.Display}




variable {Q₁ Q₂ Z : Geom.Group A} {z₁ z₂ : Word A}
    {L₁ L₂ : Trial.Cut A}

variable {v : N.Arm}

local notation "joined" => Trial.Cut.join L₁ z₁ z₂
local notation "model" => Trial.Cut.apply L₂ z₂
local notation "middle" => Trial.Cut.resume L₁ z₁

namespace Coupled
variable (d₀ : Coupled P N reserve letter start L₁ L₂ B₁ B₂ Z l v l' w z₁ z₂)


include d₀

theorem retained :
    displacement K₀ Z.run joined d₀.actual.prior=
      displacement K₀ B₂.run L₂.word (place K₀ d₀.final.division.left.good.1).prior :=
  d₀.paired.trim.trans (d₀.final.measured d₀.covered).symm

theorem position :
    Z.run.stop R₀=Z.run.output K₀ joined d₀.actual.prior+
      (displacement K₀ B₂.run L₂.word (place K₀ d₀.final.division.left.good.1).prior).val*
        B₂.run.q := by
  rw [←d₀.retained,d₀.east.rim.period]
  exact displacement_position d₀.actual.ready

end Coupled
end
end GSH.Fixture

