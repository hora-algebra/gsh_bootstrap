module

public import GSH.Inscription.Donor
public import GSH.Inscription.Travel
public import GSH.Return.Decision

@[expose] public section

set_option autoImplicit false
namespace GSH.Delivery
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
variable {role : Physical.Role K.n} {display : Int → Prop}
open PowerTrials
open Rightward HighPair
open GSH.Return GSH.Across
variable {window origin target costs : Nat} {assign : S.tag → Int → Int → Z}
   {slot : Fin l₀} {name : Dispatch.Call p M V} {seat : Seated W F B}
   {top₀ : Int} {w'' : Word A}
variable {X : Type} {μ : Inscription.Labels C₀ X} {ξ : X}

open Incidence


structure Gauge (B : Circuit γ C₀ N) (W : Control R) (ν : Int) : Prop where
  cover : (seamMargin W:Int)≤ν
  room : ν≤S.F.N
  apart : 2*ν+9≤P.δ

theorem contact (size : Stage F B W) (gauge : Gauge B W ν)
    (edge : ∃ x e, S.B.west h₁ x ∧ (j:Int)=i+x+e*B.step)
    (receiver : Circuit.Receiver S (F.grid t) j h₀ y)
    (lo : r≤j) (hi : j≤r+seamMargin W) :
    Strip.Contact F t i r S h₁ h₀ B.step ν := by
  obtain ⟨x,e,arm,place⟩ := edge
  obtain ⟨right,z,m,near,l,h,eq,_⟩ := receiver
  have := gauge.cover
  have := gauge.room
  have := size.step;have := size.wide;have := B.high;have := B.wide
  have := size.headroom;have := size.reach
  unfold Circuit.nearby at near
  have same := size.grid
  refine ⟨⟨by omega,by omega,gauge.apart⟩,same,j,x,y,e,z,m,by omega,by omega,arm,
    place,right,l,h,by omega,by omega,?_⟩
  rwa [same]

theorem signal (size : Stage F B W)
    (ok : F.highOK S t i) (test : Strip.Contact F t i r S h₁ h₀ B.step ν)
    (present : Strip.Present F t i S.F.N.toNat (Periods.onset S) r B.step)
    (table : Y → Intervals.Table s S)
    (lo : r≤j) (hi : j≤r+slack) :
    HighPair.Direct F S (desk F B table ν) t i j slack (pair (S.west h₁) (S.east h₀)) := by
  have := size.width
  have := Periods.limits S
  have := F.space.facts
  have wide : S.F.N.toNat≤radius s := by unfold radius;omega
  have large : B.step≤2*(Startup.cap s B.early:Int) := by
    unfold Startup.cap
    change B.step≤2*((B.step.toNat+s.R+len B.early:Nat):Int)
    omega
  have early : Periods.onset S≤s.R := by omega
  have div : B.step∣B.early.horizon := Int.dvd_mul_right ..
  have act := Strip.service (J:=Startup.Reading F)
    (give:=(Sum.inl : Strip.Point s g S.F.N.toNat → Startup.Point s g B.early))
    wide large early present div test (desk_mark (F:=F) (table:=table) (t:=t) (i:=i) (B:=B) (ν:=ν))
    (fromGap R.letter t i) (F.zeta t i) (elapsed F t i) (total F t i)
  obtain ⟨v,pay,res⟩ := act
  rw [←issued ok] at pay
  refine ⟨ok,⟨_,pay⟩,r,hi,by omega,?_⟩
  rw [HighPair.request ok pay.1,pointAt ok pay.2.1,HighPair.add_front]
  change _ = (F.line t).pick (frontAt s _ r)
  exact congrArg (fun z => (F.line t).pick (frontAt s (pair (S.west h₁) (S.east h₀)) z)) res

end
end GSH.Delivery
