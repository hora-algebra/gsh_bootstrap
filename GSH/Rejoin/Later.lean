module

public import GSH.Startup.Enclosed
public import GSH.Mixed.Geom.HorizonSides

@[expose] public section

/-! The literal right preserves all queried sites, including the
possible adjustment before a compulsory visit. -/
set_option autoImplicit false
namespace GSH.Rejoin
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
open GSH.Survey GSH.Startup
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
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {h : High.Line A} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}

structure Stage (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (W : Control R) : Prop extends Startup.Range F B where
  wide : 100*(s.R:Int)≤B.Ys
  early : 4*(W.pre:Int)+B.reach≤π.Z
  lag : S.F.N≤B.reach
  delay : 5*S.F.N≤F.P.program.delay

theorem symm (h : Boundary.Close F t u j j') : Boundary.Close F u t j' j :=
  ⟨h.toSuffix.symm,h.later,h.early⟩

theorem blocked (h : Boundary.Close F t u j j') (far : j+200*s.R≤r)
    (same : r+j'=r'+j) (a₁ : Survey.blocked F t r) :
    Survey.blocked F u r' := by
  obtain ⟨k,_,live,l,b⟩ := a₁
  have := F.space.facts
  have := F.space.align
  have later : 140*s.R≤k-j := by omega
  have eq : j+(k-j)=k := by omega
  have k' := h.early.compulsory h.shield later (show
      Tape.compulsory T R s t (j+(k-j)) by rwa [eq])
  exact ⟨j'+(k-j),h.hb,k',by omega,by omega⟩

theorem bare (h : Boundary.Suffix F t u j j') (near : j≤x+F.P.program.delay)
    (eq : x+j'=x'+j) :
    Circuit.raw S (F.grid t) x=Circuit.raw S (F.grid u) x' := by
  rw [show x'=x+((j':Int)-j) by omega,Circuit.raw,Circuit.raw,top_move _ (h.grid near)]
  omega

theorem distance (h : Boundary.Suffix F t u j j') (near : j≤x+F.P.program.delay)
    (eq : x+j'=x'+j) :
    Circuit.piece S (F.grid t) x=Circuit.piece S (F.grid u) x' := by
  rw [show x'=x+((j':Int)-j) by omega]
  exact (distance_move _ _ (h.grid near)).symm

theorem receiver (h : Boundary.Suffix F t u j j') (long : 5*S.F.N≤F.P.program.delay)
    (there : Circuit.Receiver S (F.grid t) j h₀ y) :
    Circuit.Receiver S (F.grid u) j' h₀ y := by
  obtain ⟨r,k,η,near,lo,hi,top',tail⟩ := there
  have := S.F.toFrame.positive
  unfold Circuit.nearby at near
  have p := h.grid (x:=k) (by omega)
  refine ⟨r,k+((j':Int)-j),η,by unfold Circuit.nearby;omega,lo,hi,?_,?_⟩
  · rw [top_move _ p];omega
  intro yes
  rw [p]
  exact tail yes

end
end GSH.Rejoin
