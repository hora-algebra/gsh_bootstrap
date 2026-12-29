module

public import GSH.PortJoins.Right
public import GSH.PortJoins.Left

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


open GSH.HighGate GSH.Bridging GSH.Mixed.Geom
local notation "port₀" => (Wake.port length φ.step.read (policy φ (germ strong)))
local notation "data₀" => Highlights.port N' s f b R₂ []

variable {table₀ : Highlights.Alphabet k s b → GSH.Intervals.Table s S}
    {seat : GSH.Startup.Seated (φ.area.control N' reserve letter) A₀ (φ.stage.circuit N')}
    {ν : Int} {Θ η slack base l₁ budget : Nat}
    {E₁ : Ledger A₀}
    {plan : Bridging.Settings seat table₀ ν clock slack base l₁ E₁}
    {μ₂ : Inscription.Labels C (Ink U M V × U.Point)}
    {encode : Vetting.Page U b → φ.Title Y} {x₀ y₀ : V} {raw : Word A}
local notation "gate₀" => Handoff.gate (Wake.port length φ.step.read ask₀)
local notation "high" => HighGate.chosen plan μ₂ φ.stage.wiring encode φ.step.read
    (gate₀) data₀ Θ η
local notation "low₀" => chosen strong N' reserve letter f forms
local notation "measure₀" => observer strong N' reserve letter f

variable (ready : G₀.Ready length) (mature : μ.order≤P.τ)
    (checked : HighGate.Seal plan (Highlights.port N' s f b (φ.area.chart N' reserve letter) []) f)
    (offers : HighGate.Supply plan μ₂ φ.stage.wiring encode φ.step.read
      (Wake.port length φ.step.read (policy φ (germ strong))).gate
      (Highlights.port N' s f b (φ.area.chart N' reserve letter) []) Θ η budget)
    (trade : Trades plan.run E₁ k.lens L clock.coarse l₁ forms (policy φ (germ strong)))

include ready mature checked offers trade

set_option maxHeartbeats 3000000 in
theorem joinsLH : (low₀).Joins (high) R₂ measure₀ := by
  rintro x y c d ⟨_,_,_,_,_,_,_,_,_,a,rfl,u⟩ ⟨_,b,rfl⟩ z w _ pads view
  exact oneLH strong ready mature checked offers trade b u pads view

set_option maxHeartbeats 3000000 in
theorem joinsHL (fits : Fits k s) : (high).Joins (low₀) R₂ measure₀ := by
  rintro x y c d ⟨_,a,rfl⟩ ⟨_,_,_,_,_,_,_,_,_,b,rfl,v⟩ z w _ pads view
  exact oneHL strong ready mature checked offers trade a v fits pads view

set_option maxHeartbeats 4000000 in
theorem assembled (fits : Fits k s) (enough : 9<c) (extra : Y)
    (small : length≤80*(ground N' reserve).base)
    (plenty : forms.Plenty length (fun ω z => {ω with now:=z}))
    (abundant : (high).High R₂)
    (hh : (high).Joins (high) R₂ measure₀) : Whole.Rooted T :=
  root_system strong ready mature plan.cfg.laws f
    (issues strong small enough extra plenty f) abundant
    (joins strong ready mature fits plan.cfg.laws checked.fit trade.move f)
    (joinsLH strong ready mature checked offers trade)
    (joinsHL strong ready mature checked offers trade fits)
    hh

end Calibration.Phase
end
end GSH.Fixture

