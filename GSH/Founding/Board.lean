module

public import GSH.Founding.Choose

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

theorem same_board {H : Type} {u v : Board K H Y g.d}
    (h : u.calls=v.calls) (k : u.path=v.path) : u=v := by
  cases u
  cases v
  cases h
  cases k
  rfl

theorem restored (F : Almanac T R s code length Y) (E₀ : Terminal.Early L C)
    (table : Y → Intervals.Table s S) (ν : Int) (pos : 0<E₀.horizon)
    (long : 2*g.d≤Startup.len E₀) :
    Startup.board (reset F) E₀ table ν pos = Startup.board F E₀ table ν pos := by
  have fit : g.d≤Startup.radius s := by
    have := F.space.facts
    unfold Startup.radius
    omega
  apply same_board (g:=g)
  · funext t i
    exact same_choose table ν F fit long
  · funext t i x
    exact same_path (g:=g) (R:=R) (s:=s) (E₀:=E₀) x

theorem projected (F : Almanac T R s code length Y) (E₀ : Terminal.Early L C)
    (table : Y → Intervals.Table s S) (ν : Int) (pos : 0<E₀.horizon)
    (long : 2*g.d≤Startup.len E₀) (laws : Laws T) :
    (reset F).Prompt S (Startup.board F E₀ table ν pos) := by
  rw [←restored F E₀ table ν pos long]
  exact Almanac.SmoothPrompt.prompt (Startup.prompt E₀ table ν pos laws)

end
end GSH.Founding
