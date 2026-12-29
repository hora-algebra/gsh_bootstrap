module

public import GSH.Delivery.Docket
public import GSH.Delivery.Static

@[expose] public section

/-! Transport a static receipt to the actual donor tape, without
assuming identical projections beyond the preserved window. -/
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

namespace Still
variable (h : Still F B C₁ table ν t i j h₀ y)
include h

theorem equips (val : Z) (west : Portage F P₀ w w' o' t u i a j)
    (pure : Plain F S u i j) (origin₀ : Boundary.Key W w a) :
    SentAs F B C₁ P₀ w' a i j u h₀ val :=
  .inl ⟨transferKey origin₀ west.prefixRaw,h.bid.fixed.carried (shared west pure) (common_slice west)⟩

theorem moves (val : Z) (size : Stage F B W)
    (k : Boundary.Key W w a) (west : Portage F P₀ w w' o' t u i a j)
    (pure : Plain F S u i j) (rel : Related F B t u i j)
    (win : Window F B t u j j)
    (limit : Limited T R B t j) (limit' : Limited T R B u j) :
    ReceiptAs F B C₁ table ν P₀ w' o' a b i j u h₀ y val := by
  refine ⟨h.dest.moved size win limit limit',.inl ⟨transferKey k west.prefixRaw,?_⟩⟩
  rcases h.bid with ⟨fam,veto,old,ban⟩|⟨d,key,veto,mc,role,old,grade,ρ,f,ω,view⟩
  · exact .inl ⟨fam,veto,rel.standard old,win.ban limit' ban⟩
  refine .inr ⟨d.prior (shared west pure),key,veto,mc,role,rel.far old,grade,ρ,shift f ((j:Int)-j),ω,?_⟩
  exact win.backup limit h.dest.seen view rfl

end Still
end
end GSH.Delivery
