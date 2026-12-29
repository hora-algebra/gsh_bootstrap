module

public import GSH.Meetings.Central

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


variable (one : WithPanel F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ w o P₀ a b U)
    (two : WithPanel F B C₁ u i' j' ρ' r' q f' c' h₀ β' e' α' ℓ₁ a₃ v₁ w' o' P₀ a' b' U')
    (known : Deep F B C₁ t i j r q f c h₀ β y e α ℓ₀ (U.run.count R) pad₀ a₂ a₄ v₀ v₂)

include one two known


theorem advance
    (laws : Laws T) (atLast : AtLast F) (fin : F.Final)
    (size : Stage F B W) (ctrl : Counted W N)
    (past : TwinSuffix T W w w' b b' o o' t u)
    (high : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (high' : HighOrigin P₀ w' o' (F.actual u hb) nn a' b' n₁ i')
    (pure : Plain F S t i j) (pure' : Plain F S u i' j')
    (sc : Counter.Fits N.s g) (sl : S.F.N≤slack) (grid : F.P.program.S∣B.step)
    (env : Environment F B table ν W t i j w b o)
    (env' : Environment F B table ν W u i' j' w' b' o')
    (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag)
    (auth : Circuit.authorizes C₀ π h₀)
    (dst : Outlet C₁ N B.reg ρ' f' B.step r' j' h₀ a₄ v₂)
    (age : directedAge R q (shift f' r') r' j'=v₂.face.age N.s)
    (seen : Circuit.Receiver S (F.grid u) j' h₀ y)
    (offer : S.Far key veto (Sheet F B t i) (line R.letter (letters t)) i
      (F.zeta t i) (S.F.lev K.n).L .positive h₀ β (j-i:Int) y)
    (left : PowerTrials.West (S.X.atKey key) S.B h₀ β' (j'-i':Int) (S.F.lev K.n).L
      (High.cut (fromGap R.letter u i') 0 (j'-i':Int))) :
    HighPair.Direct F S (desk F B table ν) u i' j' slack (S.read h₀) ∨
      (Retains F S (desk F B table ν) t u i i' j j' ∧
        Kin F B C₁ P₀ w w' o o' t u a a' b b' i i' j j' h₀ y ∧
        (π.plain h₀=true ∨ v₀.tag=v₁.tag)) := by
  obtain ⟨pad,other⟩ := two.positive high'.fit sc size grid seen dst age
  have flat := two.ground size other.head
  have := other.head.sum
  have := two.inlet.nominal.1;have := two.inlet.nominal.2
  have := (size.digit u i').2
  by_cases k : π.plain h₀=true ∨ v₁.tag=v₂.tag
  · obtain ⟨a,d⟩ := Across.together one two known other laws atLast fin size ctrl
      past high high' pure pure' safe k
    apply Or.imp_right _ (verified flat pure'.active (by omega) (by omega) (known.success other laws size
      env env' a d (one.ground size known.head) flat safe k offer left))
    intro out
    refine ⟨out,.inr ⟨ρ,ρ',r,r',q,f,f',c,c',β,β',e,e',α,α',ℓ₀,ℓ₁,a₂,a₃,a₄,v₀,v₁,v₂,U,U',pad₀,pad,one,two,known,other,safe,k⟩,?_⟩
    rcases safe with yes|hs
    · exact Or.inl yes
    exact Or.imp_right (fun z => hs.trans z.symm) k
  have no : π.plain h₀=false := Bool.eq_false_iff.mpr fun h => k (.inl h)
  have ans := other.direct env'.script env'.free auth no (fun h => k (.inr h)) left
  exact .inl (delayed flat pure'.active (by omega) (by omega) ans.2)

end
end GSH.Meetings
