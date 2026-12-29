module

public import GSH.Later.After

@[expose] public section

/-! The interval readout uses a frame starting no more than ten
clock lengths before the current visit. Such a frame lies wholly
inside the common tape, even when its last letter is very far away. -/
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

namespace After
variable (h : After F t u j j')
include h

theorem piece (late : j+s.R<i) (a : i+j'=i'+j) (b : r+j'=r'+j)
    (existsFrame : Intervals.Piece L t i r B₂) :
    Intervals.Piece L u i' r' B₂ := by
  obtain ⟨k,d,common⟩ := h.together
  obtain ⟨l,m,x,left,right,le,ri⟩ := common.share
  obtain ⟨span,jump,f,v,sp,legal,start,last,read⟩ := existsFrame
  rw [List.append_assoc] at sp
  have eq : l++x=jump++(f.emit++v) := left.symm.trans sp
  rcases List.append_eq_append_iff.mp eq with ⟨w,e,s⟩|⟨w,e,s⟩
  · rw [e,head_advance] at start
    refine ⟨by omega,m++w,f,v,?_,legal,?_,?_,read⟩
    · rw [right,s];simp only [List.append_assoc]
    · rw [head_advance];omega
    unfold endAt at *
    rw [e,head_advance] at last
    rw [head_advance];omega
  rw [e,head_advance] at le
  omega

theorem fits (delay : 12*s.δ≤n) (key : Intervals.Key A M Y g.d (Intervals.zone s) b)
    (yes : key.fits L q t (j+n) (j+r)) :
    key.fits L q u (j'+n) (j'+r) := by
  obtain ⟨lo,period,l,m,start,last,ok⟩ := yes
  have := F.space.large;have := F.space.facts
  have bound := key.bounds
  unfold Intervals.zone at bound
  have lengths := ok.1
  refine ⟨by omega,period,l-j+j',m-j+j',by omega,by omega,?_⟩
  exact h.piece (by omega) (by omega) (by omega) ok

theorem value (delay : 12*s.δ≤n) :
    Intervals.value L (Intervals.zone s) b q t (j+n) (j+r)=
      Intervals.value L (Intervals.zone s) b q u (j'+n) (j'+r) := by
  apply congrArg Intervals.pick
  funext k
  exact propext ⟨h.fits delay k,h.symm.fits delay k⟩

end After
end
end GSH.Later
