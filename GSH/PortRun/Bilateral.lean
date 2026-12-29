module

public import GSH.PortRun.Explained
public import GSH.PortRun.Low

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
    {ρ₀ : Founding.Roll D A M V (Material s S k.ticks) b e.early.d.toNat}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) (Content p M V)
      (Publication p M V ρ₀.cap) (Founding.Reporting D M V) e.early.d.toNat}
    {φ : Calibration.Phase G₀ length μ P}
    {N' : φ.System (Vetting.Page U b) c}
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
    {title title' : φ.Title (Vetting.Page U b)}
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

open GSH.HighJoins
variable {seat : GSH.Startup.Seated (φ.area.control N' reserve letter) A₀ (φ.stage.circuit N')}
    {ν : Int} {Θ η slack base l₁ budget : Nat}
    {E₁ : Ledger A₀}
    {plan : Bridging.Settings seat (fun x => x.extra.1) ν clock slack base l₁ E₁}
    {μ₂ : Inscription.Labels C (Ink U M V × U.Point)}

    {schedule : GSH.Control.Scales}
local notation "gate₀" => Handoff.gate (Wake.port length φ.step.read ask₀)

set_option maxHeartbeats 4500000 in
theorem bilateral
    (camp : HighGate.Campaign plan φ.step.read gate₀ schedule Θ η budget)
    (valid : ρ₀.Valid plan.run E₁ l₁)
    (same : G₀=(plan.run.press E₁ ρ₀.cap ρ₀.form).agenda)
    (kit : Founding.LowSetup plan.run E₁ k.lens L clock.coarse l₁ base)
    (bd₀ : Bidding.spread E₁.times.near+2202≤budget)
    (bd₁ : 3000*p.L.H+2300≤budget)
    (bd₂ : 1002202≤budget)
    (late : E₁.radius≤Θ+1)
    (f : Defaults D M V) (μ₂ : Inscription.Labels C (Ink U M V × U.Point))
    (mature : μ.order≤P.τ) (fits : Fits k s) (many : 9<c)
    (enough : 100*(E₁.times.terminal+2*E₁.radius+12000+1)+202≤budget)
    (warm : Dossier.CanRejoin plan.run E₁ Θ) : Whole.Rooted T := by
  have ticket := valid.ticketed kit camp.supply.available same φ.step.read ask₀
  obtain ⟨forms,trade,plenty⟩ := ticket.abundant
  have room : inwardSpace s (ground N' reserve) C₀
      (PortPack.scope (PortPack.budget p l₁ E₁.radius)) := by
    apply Nat.le_trans _ kit.terms.room
    apply Nat.add_le_add_right
    unfold stripLength
    apply Nat.mul_le_mul_right
    apply Nat.add_le_add_right
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_right
    unfold PortRight.cost
    omega
  have ready : G₀.Ready length := by
    rw [same]
    exact valid.ready camp.supply.available plan.cfg.fin
  exact resolved (encode:=encodePage φ) (decode:=decodePage φ)
    strong camp trade.width (fun _ => rfl) bd₀ bd₁ bd₂ late f μ₂ ready mature fits
    many (emptyPage U b) enough warm kit.terms.wide.toSufficient kit.limits room trade plenty

end Calibration.Phase
end
end GSH.Fixture

