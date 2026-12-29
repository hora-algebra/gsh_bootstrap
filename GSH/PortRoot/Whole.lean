module

public import GSH.PortPair.Low
public import GSH.PortRoot.Request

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

variable (strong : φ.special)

variable {C₀ : Geom.Code A M}
    {A₀ : Almanac T (φ.area.chart N' reserve letter) s C₀ length (Highlights.Alphabet k s b)}
    {forms : Forms D φ.step.read}
    {B₃ : Barrier} {W' : LowSite (φ.area.control N' reserve letter) w₂ B₃}
    {α' : k.Opening} {ω' : Incidence.Closing D M V} {post' post : φ.Post}
    {title title' : φ.Title Y}
    {l₀ w₀ l₃ w₃ : N'.Arm} {J₁ : Wake.Source length φ.step.read φ.Post}
    {h : W.Issued φ.inlet α₀ ω₀ post title l₀ w₀}
    {h' : W'.Issued φ.inlet α' ω' post' title' l₃ w₃}
    {m₀ : Wake.Target G₀ φ.Post}
local notation "actual" => h.trial.join z₁ z₂
local notation "ask₀" => policy φ (germ strong)
local notation "guide" => Hot.Rules.engine (G₀.real (Handoff.witness (restore strong))) T

variable {v₀ : V}
local notation "origin" => Wake.Source.root length φ.step.read φ.Post v₀
local notation "init" => fun z => Wake.Source.genesis G₀ v₀
    (Geom.Control.project K₂ z T (Highlights.port N' s f b R₂ z))


variable (ready : G₀.Ready length) (mature : μ.order≤P.τ)
    (fits : Fits k s) (laws : Laws T)
    (d₀ : h.Mounted (Wake.Source.root length φ.step.read φ.Post v₀) (policy φ (germ strong)) f φ.reading forms)
    (d₁ : h'.Mounted (Wake.Source.root length φ.step.read φ.Post v₀) (policy φ (germ strong)) f φ.reading forms)
    (fit : Almanac.Sufficient k.lens A₀)
    (move : Transfers T (φ.area.chart N' reserve letter) s length forms (policy φ (germ strong)))
include ready mature fits laws fit move

include d₀ d₁ in
theorem splice (pads : Iter (R₂).pad z₁) (view : Trial.East R₂ h'.trial z₂) :
    (guide).answer T ((init) actual)=(guide).answer T (h'.birth ask₀ f φ.reading z₂) :=
  low strong ready mature fits laws d₀ d₁ fit move pads view
    (initialized strong d₀.length_ok _)

include d₁ in
theorem again (view : Trial.East R₂ h'.trial z₂) :
    (guide).answer T ((init) (h'.trial.apply z₂))=
      (guide).answer T (h'.birth ask₀ f φ.reading z₂) := by
  have eq := splice strong ready mature fits laws d₁ d₁ fit move h'.available.1.pads view
  rw [Trial.Cut.join,←List.append_assoc,Trial.take_part _ h'.trial.order] at eq
  exact eq

include d₀ d₁ in
theorem whole (pads : Iter (R₂).pad z₁) (view : Trial.East R₂ h'.trial z₂) :
    (guide).answer T ((init) actual)=(guide).answer T ((init) (h'.trial.apply z₂)) :=
  (splice strong ready mature fits laws d₀ d₁ fit move pads view).trans
    (again strong ready mature fits laws d₁ fit move view).symm

end Calibration.Phase
end
end GSH.Fixture

