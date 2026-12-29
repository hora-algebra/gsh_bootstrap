module

public import GSH.Mooring.Low

@[expose] public section

/-!
Application on the actual nested alphabets, where the clock
must be independent of the external state it transports.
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

namespace Calibration.Phase

variable {Fields Keys Origins : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {φ : Calibration.Phase G₀ length μ P}
    {N' : φ.System Y c}
    {W : LowSite (φ.area.control N' reserve letter) w₁ B₀}

variable {ask : Wake.Request φ.step.read φ.Post}
    {J₀ : Wake.Source length φ.step.read φ.Post}
    {α₀ : k.Opening} {ω₀ : Incidence.Closing D M V}
    {post₀ : φ.step.read.C.Prefix} {extra : Y}

local notation "K₂" => φ.area.control N' reserve letter
local notation "R₂" => φ.area.chart N' reserve letter

open Geom
variable {C₀ : Code A M} {h₀ : Nat}
    {A₀ : Almanac T (φ.area.chart N' reserve letter) s C₀ h₀ (Highlights.Alphabet k s b)}
    {B₃ : Barrier} {W' : LowSite (φ.area.control N' reserve letter) w₂ B₃}
    {α' : k.Opening} {ω' : Incidence.Closing D M V} {post' post : φ.Post}
    {title title' : φ.Title Y}
    {l₀ w₀ l₃ w₃ : N'.Arm} {J₁ : Wake.Source length φ.step.read φ.Post}
    {h : W.Issued φ.inlet α₀ ω₀ post title l₀ w₀}
    {h' : W'.Issued φ.inlet α' ω' post' title' l₃ w₃}
    {m₀ : Wake.Target G₀ φ.Post}
local notation "actual" => h.trial.join z₁ z₂

theorem dispatch (ready : G₀.Ready length) (mature : μ.order≤P.τ)
    (fits : Fits k s)
    (d₀ : h.Fed J₀ ask f φ.reading) (d₁ : h'.Fed J₁ ask f φ.reading)
    (fit : Almanac.Sufficient k.lens A₀)
    (size : h₀≤80*(ground N' reserve).base)
    (pads : Iter (R₂).pad z₁)
    (view : Trial.East R₂ h'.trial z₂)
    (sound : J₀.Sound ask m₀ (Geom.Control.project K₂ actual T
      (Highlights.port N' s f b R₂ actual))) :
    h.Apart h' s f b h₀ z₁ z₂ ∨
    Hot.Certification Aux (φ.dial N' reserve letter)
      (G₀.transfer (Wake.port length φ.step.read ask))
      h.trial.side h'.trial.side m₀ (h'.birth ask f φ.reading z₂) :=
  d₀.low d₁ fit size fits φ.good (φ.correct _ _ _ ready mature) pads view sound

end Calibration.Phase
end
end GSH.Fixture

