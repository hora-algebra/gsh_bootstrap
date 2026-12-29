module

public import GSH.Startup.Profile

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

def policy (g : RawScale) (E₀ : Terminal.Early γ C₀) (table : Y → Intervals.Table s S)
    (ν : Int) (h : 0<E₀.horizon) :
    Survey.Policy K s g (Option (Y × Int)) (Point s g E₀) where
  names := points
  route := route
  n := radius s
  cap := cap s E₀
  m := E₀.horizon
  thin := Nat.le_refl _
  pos := h
  decide := choose E₀ table ν

def board (F : Almanac T R s C L Y) (E₀ : Terminal.Early γ C₀)
    (table : Y → Intervals.Table s S) (ν : Int) (h : 0<E₀.horizon) :=
  Survey.board (Reading F) (policy g E₀ table ν h)

theorem prompt (E₀ : Terminal.Early γ C₀) (table : Y → Intervals.Table s S) (ν : Int)
    (h : 0<E₀.horizon) (laws : Laws T) :
    F.SmoothPrompt S (board F E₀ table ν h) := Survey.prompt _ _ _ laws

def scan (F : Almanac T R s C L Y) (E₀ : Terminal.Early γ C₀) (t : Tape A M Y g.d) (i : Nat) :=
  (Reading F).input (radius s) (cap s E₀) E₀.horizon t i

abbrev desk (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) := board F B.early table ν B.horizon_pos

theorem desk_mark : ((desk F B table ν).calls t i).mark=focus B.early ν (scan F B.early t i) :=
  mark _ _ _ _

structure Fits (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) : Prop where
  grid : F.P.N*F.P.D=S.F.N
  δ : F.P.D=P.D
  scale : π.d=g.d
  reach : 0≤B.reach
  short : B.reach≤g.d
  room : 300*B.Ys≤radius s

theorem zero (h : F.highOK S t i) (eq : F.P.D=P.D) :
    posAt (scan F E₀ t i) P.D=F.zeta t i := by
  have e := F.inside h.1 h.2.2.2.1
  have := (F.line t).next_adv i
  change (pocket F (radius s) t i).zeta P.D 0=_
  rw [Pocket.zeta,pocket_bare F (by omega) (by omega),Int.add_zero,←eq]
  exact natural F t (by omega)

theorem scalar (F : Almanac T R s C L Y) (t : Tape A M Y g.d) (i : Nat) :
    (i:Int)+F.zeta t i=(F.chart t).scalar i := by
  have e : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
  unfold Almanac.zeta
  omega

namespace Fits
variable (fit : Fits F B)
include fit

theorem digit (t : Tape A M Y g.d) (i : Nat) : Digit S.F.N (F.zeta t i) := by
  have h : ((F.chart t).scalar i:Int)<i+F.P.N*F.P.D := by
    change ((F.P.scalar _ _ i):Int)<_
    rw [F.P.exact]
    exact (F.P.span _ _ _).2
  rw [fit.grid,← scalar] at h
  exact ⟨Int.natCast_nonneg _,by omega⟩

theorem large : 2*g.d≤len B.early := by
  have := B.wide
  have := fit.scale
  change _≤(5*B.Ys).toNat
  omega

theorem width : S.F.N.toNat≤g.d := by
  have := B.high
  have := fit.scale
  omega

theorem early (t : Tape A M Y g.d) (i : Nat) :
    start B.early (F.zeta t i)≤s.R := by
  have u := fit.digit t i
  have := fit.width
  have := F.space.facts
  have := fit.short
  change ((F.zeta t i:Int)+B.reach).toNat≤s.R
  unfold Digit at u
  omega

theorem position (t : Tape A M Y g.d) (i : Nat) :
    (i:Int)+start B.early (F.zeta t i)=(F.chart t).scalar i+B.reach := by
  have := scalar F t i
  have := fit.reach
  change (i:Int)+(((F.zeta t i:Int)+B.reach).toNat:Int)=_
  omega

end Fits

end
end GSH.Startup
