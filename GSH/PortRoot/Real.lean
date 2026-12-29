module

public import GSH.PortRoot.Choices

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


theorem joins (ready : G₀.Ready length) (mature : μ.order≤P.τ)
    (fits : Fits k s) (laws : Laws T)
    (fit : Almanac.Sufficient k.lens A₀)
    (move : Transfers T R₂ s length forms ask₀)
    (f : Defaults D M V) :
    (chosen strong N' reserve letter f forms).Joins (chosen strong N' reserve letter f forms)
      R₂ (observer strong N' reserve letter f) := by
  rintro x y c d ⟨_,_,_,_,_,_,_,_,_,a,rfl,u⟩ ⟨_,_,_,_,_,_,_,_,_,b,rfl,v⟩ z w _ pads view
  exact whole_distinct strong ready mature fits laws u v fit move pads view

def rootCursor (N' : φ.System Y c)
    (reserve : Nat) (letter : A) (f : Defaults D M V) (u : Word A) :=
  (Wake.Source.genesis G₀ T.zero ((φ.area.control N' reserve letter).project u T
    (Highlights.port N' s f b (φ.area.chart N' reserve letter) u))).toCursor

theorem realizes (ready : G₀.Ready length) (mature : μ.order≤P.τ)
    (laws : Laws T) (f : Defaults D M V) :
    (∀ w, (guide).remaining (rootCursor N' reserve letter f w).state=T.prod w) ∧
    (guide).Valid T ∧
      ∀ x w, (guide).answer T ((rootCursor N' reserve letter f w).atValue x)=
        observer strong N' reserve letter f x w :=
  ⟨fun w => (K₂).project_prod _ w laws (φ.correct _ _ _ ready mature).stable,
    (G₀.real (Handoff.witness (restore strong))).valid laws,fun _ _ => rfl⟩

theorem root_system (ready : G₀.Ready length) (mature : μ.order≤P.τ)
    (laws : Laws T) (f : Defaults D M V) {low high : Whole.Choices A V}
    (l : low.Low R₂) (h : high.High R₂)
    (ll : low.Joins low R₂ (observer strong N' reserve letter f))
    (lh : low.Joins high R₂ (observer strong N' reserve letter f))
    (hl : high.Joins low R₂ (observer strong N' reserve letter f))
    (hh : high.Joins high R₂ (observer strong N' reserve letter f)) :
    Whole.Rooted T := by
  obtain ⟨slope,valid,evaluate⟩ := realizes (N':=N') (reserve:=reserve) (letter:=letter)
    strong ready mature laws f
  exact Whole.Choices.rooted l h slope valid evaluate ll lh hl hh

end Calibration.Phase
end
end GSH.Fixture

