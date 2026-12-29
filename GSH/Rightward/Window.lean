module

public import GSH.HighPair.Flat
public import GSH.HighPair.Positive
public import GSH.Mixed.Geom.SightSides

@[expose] public section

/-! Every read used by the physical right fits in one finite window.
The estimate is independent of the eventual high-search radius. -/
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

def extent (g : RawScale) (B : Circuit γ C₀ N) :=
  shelter g+1000*B.Ys.toNat+100*g.d+40*N.s.C.toNat*g.d+γ.k.toNat+P.pad.toNat

theorem ample (fit : Fits F B) : (shelter g:Int)+1000*B.Ys+100*π.d≤extent g B := by
  have := fit.scale
  unfold extent
  omega

def Limited (T : Action A M V) (R : Raw A g) (_B : Circuit γ C₀ N)
    (t : Tape A M Y g.d) (j : Nat) :=
  ∀ {x len : Int} {ρ : Pitch π} {f : High.Line A} {ω : Int},
    (j:Int)≤x → x≤j+π.d → ρ.q≤len →
    Circuit.Sight (line R.letter (letters t)) (plainAt T R t) x len ρ f ω →
    ω≤j+(shelter g:Int)

theorem limited (fit : Fits F B) (lit : LitSuffix T W w b o t) (atJ : j=W.coord w b) :
    Limited T R B t j := by
  intro x len ρ f ω lo hi hq v
  have := ρ.pos;have := ρ.size;have := v.long;have := fit.scale
  have a := Startup.reading (i:=x.toNat) (r:=ω.toNat) (q:=ρ.q.toNat)
    (ρ:=ρ) (T:=T) (R:=R) (t:=t) (f:=f) (later₀:=len)
    (by rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]; exact v)
    (by omega) (by omega) (by omega)
  have := Boundary.shorter lit a.run (by omega)
  have := lit.light.1.fix (b+shelter g) (by omega) (Nat.le_refl _)
  omega

structure Window (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (t u : Tape A M Y g.d) (j j' : Nat) : Prop where
  fit : Fits F B
  word : ∀ {x x' : Int}, j≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
    line R.letter (letters t) x=line R.letter (letters u) x'
  live : ∀ {x x' : Int}, j≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
    (aliveAt t x ↔ aliveAt u x')
  clean : ∀ {x x' : Int}, j≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
    (plainAt T R t x ↔ plainAt T R u x')
  data : ∀ {x x' : Int}, (j:Int)-5*S.F.N≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
    Circuit.raw S (F.grid t) x=Circuit.raw S (F.grid u) x' ∧
    (F.grid t x).extra=(F.grid u x').extra ∧
    Circuit.piece S (F.grid t) x=Circuit.piece S (F.grid u) x'

theorem window (fit : Fits F B)
    (word : ∀ {x x' : Int}, j≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
      line R.letter (letters t) x=line R.letter (letters u) x')
    (live : ∀ {x x' : Int}, j≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
      (aliveAt t x ↔ aliveAt u x'))
    (clean : ∀ {x x' : Int}, j≤x → x≤j+(extent g B:Int) → x+j'=x'+j →
      (plainAt T R t x ↔ plainAt T R u x'))
    (grid : ∀ {x : Int}, (j:Int)-5*S.F.N≤x → x≤j+(extent g B:Int) →
      F.grid u (x+((j':Int)-j))=(F.grid t x).move ((j':Int)-j)) :
    Window F B t u j j' := by
  refine ⟨fit,word,live,clean,?_⟩
  intro x x' l r eq
  have mv := grid l r
  rw [show x'=x+((j':Int)-j) by omega]
  refine ⟨?_,?_,(distance_move _ _ mv).symm⟩
  · rw [Circuit.raw,Circuit.raw,top_move _ mv]
    omega
  rw [mv];rfl

namespace Window
variable (h : Window F B t u j j')
include h

theorem symm : Window F B u t j' j where
  fit := h.fit
  word := by intro x x' a b eq; exact (h.word (by omega) (by omega) eq.symm).symm
  live := by intro x x' a b eq; exact (h.live (by omega) (by omega) eq.symm).symm
  clean := by intro x x' a b eq; exact (h.clean (by omega) (by omega) eq.symm).symm
  data := by
    intro x x' a b eq
    exact let ⟨p,r,s⟩ := h.data (by omega) (by omega) eq.symm
          ⟨p.symm,r.symm,s.symm⟩

theorem trans {t' : Tape A M Y g.d} (z : Window F B u t' j' k) :
    Window F B t t' j k where
  fit := h.fit
  word := by
    intro x x' a b eq
    exact (h.word (x':=x+j'-(j:Int)) a b (by omega)).trans (z.word (by omega) (by omega) (by omega))
  live := by
    intro x x' a b eq
    exact (h.live (x':=x+j'-(j:Int)) a b (by omega)).trans (z.live (by omega) (by omega) (by omega))
  clean := by
    intro x x' a b eq
    exact (h.clean (x':=x+j'-(j:Int)) a b (by omega)).trans (z.clean (by omega) (by omega) (by omega))
  data := by
    intro x x' a b eq
    obtain ⟨r,e,m⟩ := h.data (x':=x+j'-(j:Int)) a b (by omega)
    obtain ⟨s,p,f⟩ := z.data (x:=x+j'-(j:Int)) (x':=x') (by omega) (by omega) (by omega)
    exact ⟨r.trans s,e.trans p,m.trans f⟩

end Window
end
end GSH.Rightward
