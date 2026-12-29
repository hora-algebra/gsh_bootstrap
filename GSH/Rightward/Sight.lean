module

public import GSH.Rightward.Window

@[expose] public section

/-! Translation of all points actually read by an observer on the right. -/
set_option autoImplicit false
namespace GSH.Rightward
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {len x₁' x₂' z₁' z₂' : Int}

theorem suffix (stage : Stage F B W) (sides : Boundary.Suffix F t u j j')
    (first : line R.letter (letters t) j=line R.letter (letters u) j')
    (start : (observed T R t j).2=none) (start' : (observed T R u j').2=none) :
    Window F B t u j j' := by
  refine window stage.toFits (fun a _ p => sides.all first a p)
    (fun a _ p => sides.alive a p) ?_ ?_
  · intro x x' a l p
    by_cases e : x=(j:Int)
    · rw [e,show x'=(j':Int) by omega]
      simp [plainAt,start,start']
    exact sides.plain (by omega) p
  intro x a _
  exact sides.grid (by have := stage.delay;omega)

namespace Window
variable (h : Window F B t u j j')
include h

theorem receiver (seen : Circuit.Receiver S (F.grid t) j h₀ y) :
    Circuit.Receiver S (F.grid u) j' h₀ y := by
  obtain ⟨r,k,η,near,lo,hi,top',tail⟩ := seen
  have := S.F.toFrame.positive;have := B.high;have := B.wide;have := ample h.fit
  unfold Circuit.nearby at near
  obtain ⟨p,v,_⟩ := h.data (x:=k) (x':=k+j'-(j:Int)) (by omega) (by omega) (by omega)
  refine ⟨r,k+j'-(j:Int),η,by unfold Circuit.nearby;omega,lo,hi,?_,?_⟩
  · unfold Circuit.raw at p;omega
  intro yes
  rw [←v]
  exact tail yes

theorem chart (lo : -5*S.F.N≤x) (hi : x≤extent g B) :
    history S (F.grid t) j x=history S (F.grid u) j' x :=
  (h.data (x:=j+x) (x':=j'+x) (by omega) (by omega) (by omega)).2.2

theorem near (small : nearby S x) :
    history S (F.grid t) j x=history S (F.grid u) j' x := by
  have := ample h.fit;have := B.high;have := B.wide;unfold nearby at small
  exact h.chart (by omega) (by omega)

theorem sight (limit : Limited T R B t j)
    (l : j≤x) (d : x≤j+π.d) (long : ρ.q≤len)
    (see : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) x len ρ f ω)
    (pos : x+j'=x'+j) (last : ω+j'=z₁+j) :
    Circuit.Sight (line R.letter (letters u)) (plainAt T R u) x' len ρ
      (shift f ((j:Int)-j')) z₁ := by
  have := limit l d long see;have := see.long
  have := ρ.pos;have := ρ.size;have := ample h.fit;have := B.wide
  refine ⟨shifted_least see.least _,by omega,?_,?_,?_⟩
  · intro z l' m
    exact (h.word (x:=j-(j':Int)+z) (x':=z) (by omega) (by omega) (by omega)).symm.trans
      (see.word _ (by omega) (by omega))
  · intro z l' m
    exact (h.clean (x:=j-(j':Int)+z) (x':=z) (by omega) (by omega) (by omega)).mp
      (see.clean _ (by omega) (by omega))
  intro live eq
  apply see.stop ((h.clean (by omega) (by omega) last).mpr live)
  rw [h.word (by omega) (by omega) last,eq,shift,show (j:Int)-j'+z₁=ω by omega]

theorem shared (long : j+2*π.d≤ω) (short : ω≤j+(shelter g:Int)) (pos : ω+j'=z₁+j) :
    Circuit.Shared π.d (scene (line R.letter (letters t)) f x ω)
      (scene (line R.letter (letters u)) (shift f ((j:Int)-j')) x z₁) := by
  refine ⟨rfl,?_,?_⟩
  · funext i
    change f (ω+i)=f (j-(j':Int)+(z₁+i))
    congr 1;omega
  intro z lo hi
  have := ample h.fit;have := B.wide;have := B.high;have := S.F.toFrame.positive
  exact h.word (x:=ω+z) (x':=z₁+z) (by omega) (by omega) (by omega)

theorem inspection (long : j+2*π.d≤ω) (short : ω≤j+(shelter g:Int)) (pos : ω+j'=z₁+j)
    (seen : B.inspect (scene (line R.letter (letters t)) f x ω) (ω-j)
      (history S (F.grid t) j) h₀) :
    B.inspect (scene (line R.letter (letters u)) (shift f ((j:Int)-j')) x z₁) (z₁-j')
      (history S (F.grid u) j') h₀ := by
  rw [show z₁-j'=ω-j by omega,←B.inspect_congr (trace:=history S (F.grid u) j')
    (zeta:=history S (F.grid t) j) (fun _ e => h.near e)]
  exact B.shared_inspection (h.shared long short pos).flip seen

end Window
end
end GSH.Rightward
