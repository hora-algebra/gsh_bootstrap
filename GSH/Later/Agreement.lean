module

public import GSH.Later.Signs
public import GSH.Mixed.Geom.LaterSites

@[expose] public section

/-! A common projected continuation determines the full high
response at each visit twelve lengths or more into the tail. -/
set_option autoImplicit false
namespace GSH.Later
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
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}

theorem _root_.GSH.Mixed.Cold.Late.after (h : Late F t u j j') :
    After F t u j j' := by
  refine ⟨h.suffix,0,Nat.zero_le _,?_⟩
  obtain ⟨l,r,w,e,f,v,z,_⟩ := h
  exact ⟨l,r,w,e,f,v,z⟩

theorem _root_.GSH.Mixed.Cold.Late.retains (h : Late F t u j j')
    (pos : i+j'=i'+j) (delay : j+12*s.δ≤i) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) :
    Retains F S (desk F B table ν) t u i i' j j' := by
  have a := h.after.retains (n:=i-j) (by omega) B table ν
  rwa [show j+(i-j)=i by omega,show j'+(i-j)=i' by omega] at a

variable {G : Board K H Y g.d}

theorem _root_.GSH.Rejoin.Retains.shift (a₁ : Retains F S G t u i i' j j')
    (rel : j+n'=j'+n) : Retains F S G t u i i' n n' := by
  have := a₁.time;have := a₁.first
  exact ⟨a₁.sum,a₁.signal,a₁.amount,by omega,by omega,a₁.both⟩

theorem _root_.GSH.Rejoin.Retains.flip (a₁ : Retains F S G t u i i' j j') :
    Retains F S G u t i' i j' j :=
  ⟨a₁.sum.symm,a₁.signal.symm,a₁.amount.symm,a₁.time.symm,a₁.first.symm,a₁.both.symm⟩
end
end GSH.Later
