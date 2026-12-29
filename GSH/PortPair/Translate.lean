module

public import GSH.PortPair.Transfers

@[expose] public section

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

variable {B₀ : Barrier}

variable {W : LowSite (P.control N reserve letter) w₁ B₀}
variable {ω : Incidence.Closing D M V} {post : k.post} {title : Y}


open Geom
variable {L₀ : Nat} {G₁ G₂ : Geom.Run A}

namespace Slice
variable {a₀ : Slice (P.control N reserve letter) w₁ G₁}
    {a₁ : Slice (P.control N reserve letter) w₁ G₂}
local notation "o" => Highlights.port N s f b R₀ w₁
local notation "ξ" => Highlights.labels N s f b R₀

theorem wires (small : L₀≤80*(ground N reserve).base)
    (pos : 0<L₀)
    (met : (a₀.panel T ξ).ref.Mate (a₁.panel T ξ).ref L₀ ((K₀).project w₁ T ξ)) :
    PortRight.Connects (G₁.frame K₀ w₁ a₀.prior T (o G₁ a₀.prior)) (a₀.right T o)
      (G₂.frame K₀ w₁ a₁.prior T (o G₂ a₁.prior)) (a₁.right T o) := by
  have left : ActiveFrame L₀ ((K₀).project w₁ T o) (a₀.left T o)
      (G₁.frame K₀ w₁ a₀.prior T (o G₁ a₀.prior)) (a₀.right T o) :=
    ⟨(a₀.panel T o).text,met.1.long.2.2,a₀.ready.admissible.shorter small⟩
  have right : ActiveFrame L₀ ((K₀).project w₁ T o) (a₁.left T o)
      (G₂.frame K₀ w₁ a₁.prior T (o G₂ a₁.prior)) (a₁.right T o) :=
    ⟨(a₁.panel T o).text,met.2.1.long.2.2,a₁.ready.admissible.shorter small⟩
  apply PortRight.through (t:=(K₀).project w₁ T ξ) left right _ pos
  rw [Highlights.left_bare,Highlights.left_bare]
  exact met

end Slice
end
end GSH.Fixture

