module

public import GSH.Meetings.Clean
public import GSH.Inscription.Signal

@[expose] public section

set_option autoImplicit false
namespace GSH.Meetings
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
open Delivery GSH.Positive
variable {U' : Panel W w' T u} {ρ' : Pitch π} {a₅ : H} {nn : Nat}


structure Match (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (P₀ : Pins W) (w w' : Word A) (o o' : Run A → Prior → Y)
    (t u : Tape A M Y g.d) (a a' b b' i i' j j' : Nat) (h₀ : S.tag) (y : Int)
    (table : Y → Intervals.Table s S) (ν : Int) : Prop where
  donor : Encounter F B table ν P₀ w o a b i j t
  splice : Encounter F B table ν P₀ w' o' a' b' i' j' u
  twin : TwinSuffix T W w w' b b' o o' t u
  bill : Receipt F B C₁ table ν P₀ w o a b i j t h₀ y
  room : j'+s.δ+200*s.R≤(F.line u).next i'
  main : Retains F S (desk F B table ν) t u i i' j j'
  kin : Kin F B C₁ P₀ w w' o o' t u a a' b b' i i' j j' h₀ y

theorem Match.close (m : Match F B C₁ P₀ w w' o o' t u a a' b b' i i' j j' h₀ y table ν)
    (cfg : Scheme F B W slack) : Boundary.Close F t u j j' := by
  obtain ⟨n,n₂,high⟩ := m.donor.present
  obtain ⟨n',n₁,high'⟩ := m.splice.present
  have live : j≤F.stop t :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) m.donor.pure.stop)
      (Nat.le_of_lt m.donor.pure.active.2.2.2.1)
  rw [←m.donor.env.seam,←m.splice.env.seam]
  exact Boundary.close cfg.atLast cfg.fin m.twin high high' (by rwa [m.donor.env.seam])
    (m.kin.endpoints cfg.ctrl m.twin.slide)

end
end GSH.Meetings
