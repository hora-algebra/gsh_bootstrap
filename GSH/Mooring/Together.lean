module

public import GSH.Mooring.Sides

@[expose] public section

/-!
Exact raw labels at physical low splices. In particular these
recover the post-control and the displacement field, even
when they are erased from the short mark at a closing.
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

variable {B₀ : Barrier}

variable {W : LowSite (P.control N reserve letter) w₁ B₀}
variable {ω : Incidence.Closing D M V} {post : k.post} {title : Y}

namespace LowSite

namespace Issued
variable (h : W.Issued start α ω post title l w)

variable {a₃ : Nat}

variable {B₃ : Barrier} {W' : LowSite (P.control N reserve letter) w₂ B₃}
    {α' : k.Opening} {ω' : Incidence.Closing D M V} {post' : k.post} {title' : Y}
    {w' : N.Arm}
    (h' : W'.Issued start α' ω' post' title' l' w')
open CountClock.Machine

local notation "actual" => h.trial.join z₁ z₂
local notation "part" => h.trial.resume z₁

def Revealed (_h : W.Issued start α ω post title l w) (Z : Geom.Group A) :=
  (Reading.direct N (Z.run.count R₀)).names.left=some α

theorem together (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (cov : Geom.OffsetCovariant R₀)
    (view : Trial.East R₀ h'.trial z₂)
    (west : Trial.WestLow K₀ actual h.trial.a (block W l w) Z)
    (east : Trial.EastLow K₀ actual h'.trial.b part (block W' l' w') Z)
    (diff : l.tag≠w'.tag) :
    h.Revealed Z ∧ h'.Activated actual z₂ Z part := by
  have data := PanelRead.area P N reserve letter s f b
  have left : l.face.age N.s=Z.x := by rw [west.same];exact h.asLeft.age
  have right : w'.face.age N.s=Z.y := by rw [east.same];exact h'.asRight.age
  have cnt := data.contact west.west.good (src:=.long l) (tgt:=.long w') h.left h'.right left right
  refine ⟨?_, h'.double view east.east (h.trial.given _ _ _ cov) cnt h.primary diff⟩
  unfold Revealed
  rw [Reading.from_both cnt h.primary h'.other diff]

end Issued
end LowSite
end
end GSH.Fixture

