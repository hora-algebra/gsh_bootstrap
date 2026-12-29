module

public import GSH.Survivors.Slice

@[expose] public section

/-!
One-sided arithmetic at a visible low group. The name on
the left includes the true entry data but need not predict
the full eventual support. The right reads only its own age.
-/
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


structure LowSender (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (l : N.Arm) (a₁ : Nat) (w₁ : Word A) (B₁ : Geom.Group A)
    (start : Y → Entrance e.early.d.toNat) : Prop where
  west : Geom.Group.West (P.control N reserve letter) w₁ B₁ a₁
  age : (B₁.x:Int)=l.face.age N.s
  valid : N.Left l
  low : N.low l.tag
  tick : start (N.data l.tag).extras=entrance B₁.run (P.chart N reserve letter) (place (P.control N reserve letter) west.good.1).prior

structure LowReceipt (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (w : N.Arm) (a₁ : Nat) (w₁ : Word A) (B₁ : Geom.Group A) : Prop where
  east : Geom.Group.East (P.control N reserve letter) w₁ B₁ a₁
  age : (B₁.y:Int)=w.face.age N.s
  valid : N.Right w
  low : N.low w.tag

namespace LowSender
variable (u : LowSender P N reserve letter l a₁ w₁ B₁ start)
variable (v : LowReceipt P N reserve letter w a₂ w₁ B₁)
include u v

theorem contact : N.Contact (B₁.run.count R₀) B₁.z (.long l) (.long w) := by
  have t := (ground_fits N reserve).natural _ _ _ _ u.west.good.2
  rw [u.age,v.age] at t
  exact ⟨u.valid,v.valid,t⟩

theorem joined (eq : l.tag=w.tag) :
    Agreed P N reserve letter w a₂ w₁ B₁ (place K₀ u.west.good.1).prior start :=
  ⟨v.east,(place K₀ u.west.good.1).ready,v.low,_,_,⟨u.valid,v.valid,eq⟩,
    Int.natCast_nonneg B₁.z,(u.contact v).equation,u.tick⟩

end LowSender
end
end GSH.Fixture

