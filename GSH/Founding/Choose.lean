module

public import GSH.Founding.Sample

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Recall GSH.Survey
variable {g : RawScale} {R : Raw A g} {s : GSH.Sites.Scale}
    {Y : Type} {code : Code A M} {length cap len b q i r m : Nat}
    {F : Almanac T R s code length Y}
    {t : Tape A M Y g.d} {E₀ : Terminal.Early L C} {z : Int}
variable {v : Startup.Input A M Y s g}
    (table : Y → Intervals.Table s S) (ν : Int)

theorem same_focus :
    Startup.focus E₀ ν (convertInput v) = Startup.focus E₀ ν v := by rfl

theorem same_choose (F : Almanac T R s code length Y)
    (fit : g.d≤m) (long : 2*g.d≤Startup.len E₀) :
    Startup.choose E₀ table ν ((Startup.Reading (reset F)).input m cap z t i) =
    Startup.choose E₀ table ν ((Startup.Reading F).input m cap z t i) := by
  rw [same_input]
  generalize hd : (Startup.Reading F).input m cap z t i = d
  have eq : (Periods.select (convertInput d)
      (Startup.start E₀ (Startup.posAt d G.D)) (Startup.len E₀)).map (receive g) =
      Periods.select d (Startup.start E₀ (Startup.posAt d G.D)) (Startup.len E₀) := by
    rw [←hd]
    exact same_select fit long
  unfold Startup.choose
  dsimp only
  rw [eq.symm]
  have q : Startup.posAt (convertInput d) G.D = Startup.posAt d G.D := rfl
  rw [q]
  cases Periods.select (convertInput d)
      (Startup.start E₀ (Startup.posAt d G.D)) (Startup.len E₀) with
  | none => rfl
  | some y => rfl

theorem same_path (x : Startup.Point s g E₀) :
    Survey.path (T:=T) (R:=model R) t i
      (Startup.route (g:=basic g.d g.positive) (E₀:=E₀) x) =
    Survey.path (T:=T) (R:=R) t i (Startup.route (g:=g) (E₀:=E₀) x) := by
  rcases x with (j|y)|⟨z,w⟩
  · rfl
  · exact same_far _
  · exact same_far _

end
end GSH.Founding
