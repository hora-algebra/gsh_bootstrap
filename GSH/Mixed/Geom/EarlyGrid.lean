module

public import GSH.Mixed.Geom.EarlyScale

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Geom GSH.Mixed.Cold
open GSH.Avoider GSH.Mix.Tiles GSH.Terminal GSH.Necklaces GSH.Dispatch
open scoped Classical
noncomputable section

variable {A M V E J H Y Z : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {lamp : Orbit.Lamp A} {a : Orbit.Factors lamp}
    {C : Equipment S D lamp.Q}
    {e : Line C a} {k : First e}
    {L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
    {R : Raw A g} {code : Code A M}
    {F : Almanac T R s code L Y}


namespace Extended
variable (e₀ : Extended e)


theorem factor (S : Station K G) : ∃ x : Int, x*G.D=S.F.N := by
  obtain ⟨x,h⟩ := S.F.divides
  exact ⟨x,(Int.mul_comm _ _).trans h.symm⟩

def quotient (S : Station K G) : Int := (factor S).choose

theorem product (S : Station K G) : quotient S*G.D=S.F.N := (factor S).choose_spec

def grid : Tiling e.scale where
  N := quotient S
  D := G.D
  B := 10000000*(quotient S*G.D)
  positive := G.pos
  program := Mix.Tiles.Program.large (P:=quotient S*G.D) (h:=e.h)
    (g:=e.early.d) (lead:=e.early.d)
    (by rw [product];exact S.F.toFrame.positive) e₀.width
    (by rw [product];exact e₀.roof) (by have := e.positive;omega)
  narrow := by
    rw [product]
    change S.F.N≤((e.early.d.toNat+1:Nat):Int)
    have := e.large;omega
  short := by change e.early.d<((e.early.d.toNat+1:Nat):Int);omega
  nonnegative := by
    change 0≤50*(quotient S*G.D)
    rw [product]
    have := S.F.toFrame.positive;omega

include e₀

theorem step : e₀.grid.program.S=e.early.step := by
  change e.h*(quotient S*G.D)+1=e.early.step
  rw [product,e.shape]

theorem delay : e₀.grid.program.delay=50*S.F.N :=
  congrArg (fun n : Int => 50*n) (product S)

theorem depth : e₀.grid.B=10000000*S.F.N :=
  congrArg (fun n : Int => 10000000*n) (product S)

end Extended
end
end GSH.Fixture

