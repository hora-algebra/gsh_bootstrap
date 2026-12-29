module

public import GSH.Startup.Desk

@[expose] public section

set_option autoImplicit false
namespace GSH.Startup
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles

def probe (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d) (i : Nat) :=
  start B.early (F.zeta t i)

def tracks (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d) (i : Nat) :=
  Periods.select (scan F B.early t i) (probe F B t i) (len B.early)

abbrev Detect (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i r q : Nat) (f : High.Line A) :=
  Periods.Match T R t i (probe F B t i) (len B.early) q r f

def index (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i r q : Nat) := (Reading F).value (probe F B t i) q t i r

def span (F : Almanac T R s C L Y) (t : Tape A M Y g.d) (i r : Nat) :=
  (r-(F.chart t).scalar i:Int)

structure Finding (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i r q : Nat) (f : High.Line A) (c : Sample A M Y s g) : Prop where
  atSite : F.highOK S t i
  fits : Fits F B
  hit : Detect F B t i r q f
  chosen : tracks F B t i=some c
  fromSite : c.fromSite=probe F B t i
  pitch : c.pitch=q
  file : c.file=(Reading F).item (radius s) (cap s B.early)
    B.early.horizon (probe F B t i) q t i r
  old : c.old=High.shift f r

theorem thin (F : Almanac T R s C L Y) : g.d≤radius s := by
  have := F.space.facts
  unfold radius
  omega

theorem finding (ok : F.highOK S t i) (fit : Fits F B) (hit : Detect F B t i r q f) :
    ∃ c, Finding F B t i r q f c := by
  have early : probe F B t i≤s.R := fit.early t i
  have wide : probe F B t i+len B.early≤cap s B.early := by unfold cap;omega
  obtain ⟨c,a,b,d,e,h⟩ := hit.selected (J:=Reading F) (m:=B.early.horizon) fit.large early wide (thin F)
  exact ⟨c,ok,fit,hit,a,b,d,e,h⟩

theorem found (ok : F.highOK S t i) (fit : Fits F B) (yes : tracks F B t i=some c) :
    ∃ r f, Finding F B t i r c.pitch f c := by
  have seen := Periods.selected yes
  obtain ⟨r,f,a,e,h⟩ := Periods.detected (J:=Reading F) seen (thin F)
  exact ⟨r,f,ok,fit,a,yes,seen.start,rfl,e,h⟩

def datum (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i : Nat) (c : Sample A M Y s g) :=
  survey B.early (scan F B.early t i) (F.zeta t i) c

def reply (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i r : Nat) (c : Sample A M Y s g) :=
  (datum F B t i c).use (span F t i r)

def ask (F : Almanac T R s C L Y) (table : Y → Intervals.Table s S)
    (t : Tape A M Y g.d) (i : Nat) (c : Sample A M Y s g) :=
  Intervals.ask s table (F.zeta t i) c.file.entry

end
end GSH.Startup
