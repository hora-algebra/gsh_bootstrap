module

public import GSH.Intervals.Accurate
public import GSH.Periods.Onset
public import GSH.Strip.Contact

@[expose] public section

/-! All names and sensors of the high board are determined before
the count machine is built. The span from the starting site only
has to be retained up to a fixed bound and modulo the pilot width
times the positive step. -/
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

abbrev Reading (F : Almanac T R s C L Y) := Intervals.reading F (Intervals.zone s)
abbrev Input (A M Y : Type) (s : GSH.Sites.Scale) (g : RawScale) :=
  Survey.Input A M (Option (Y × Int)) s g
abbrev Sample (A M Y : Type) (s : GSH.Sites.Scale) (g : RawScale) :=
  Periods.Sample A M (Option (Y × Int)) s g

def radius (s : GSH.Sites.Scale) := 50000000*s.R
def len (E₀ : Terminal.Early γ C₀) := (5*E₀.Ys).toNat
def cap (s : GSH.Sites.Scale) (E₀ : Terminal.Early γ C₀) := E₀.step.toNat+s.R+len E₀

abbrev Point (s : GSH.Sites.Scale) (g : RawScale) (E₀ : Terminal.Early γ C₀) :=
  Strip.Point s g S.F.N.toNat ⊕ (Seed s g × TPoint E₀.Ys)

theorem points : Listed (Point s g E₀) :=
  Strip.points.sumType (((Listed.fin _).prod (Listed.fin _)).prod (Listed.fin _))

def route : Point s g E₀ → Survey.Route s g
  | .inl v => Strip.route v
  | .inr (c,y) => ⟨some c,Terminal.relative y⟩

variable (E₀ : Terminal.Early γ C₀)

def posAt (v : Input A M Y s g) (D : Int) := v.initial.zeta D 0

def start (z : Int) := (z+E₀.reach).toNat

def survey (v : Input A M Y s g) (z : Int) (c : Sample A M Y s g) : Terminal.Survey A where
  q := c.pitch
  span := (c.file.residue-z)%E₀.horizon
  informed := c.file.entry.isSome
  later := c.file.suffix.isSome && decide (E₀.step≤2*((c.file.width:Int)-start E₀ z))
  extra := c.file.entry.isSome && decide (Periods.extra S v.initial (start E₀ z) c.pitch)
  head := fun x => v.initial.zeta P.D (z+x)
  phase := c.old
  letters := c.letters
  east := (c.file.suffix.getD v.initial).zeta P.D
  bare := (c.file.suffix.getD v.initial).bare

def focus (ν : Int) (v : Input A M Y s g) :=
  Strip.priority S S.F.N.toNat (Periods.onset S) E₀.step ν
    (H:=Point s g E₀) Sum.inl v

def send (y : Seed s g) (x : TPoint E₀.Ys) : Point s g E₀ := .inr (y,x)

def choose (table : Y → Intervals.Table s S) (ν : Int) (v : Input A M Y s g) :
    Station.Calls p M V (Point s g E₀) K.n :=
  let z := posAt v P.D
  match Periods.select v (start E₀ z) (len E₀) with
  | none => ⟨focus E₀ ν v,none,none⟩
  | some c => E₀.calls (Intervals.ask s table z c.file.entry) (send E₀ c.seed)
      (focus E₀ ν v) z (some (survey E₀ v z c))

theorem mark (table : Y → Intervals.Table s S) (ν : Int) (v : Input A M Y s g) :
    (choose E₀ table ν v).mark=focus E₀ ν v := by
  unfold choose
  dsimp only
  split <;> rfl

end
end GSH.Startup
