module

public import GSH.Meetings.Advance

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


variable {val val' : Z}
variable (cfg : Scheme F B W slack)
    (exA : Encounter F B table ν P₀ w o a b i j t)
    (exB : Encounter F B table ν P₀ w' o' a' b' i' j' u)
    (past : TwinSuffix T W w w' b b' o o' t u)
    (bill : ReceiptAs F B C₁ table ν P₀ w o a b i j t h₀ y val)
include cfg exA exB past bill

theorem bothFixed (k : Boundary.Key W w' a') (west : Fixed C₀ R u i' j' h₀) :
    HighPair.Direct F S (desk F B table ν) u i' j' slack (S.read h₀) ∨
      (Retains F S (desk F B table ν) t u i i' j j' ∧
        Kin F B C₁ P₀ w w' o o' t u a a' b b' i i' j j' h₀ y) := by
  rcases bill.bid with ⟨key,old⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,_⟩
  · obtain ⟨_,_,high⟩ := exA.present
    obtain ⟨_,_,high'⟩ := exB.present
    exact Or.imp_right (fun out => ⟨out,.inl ⟨key,k⟩⟩) (staticReturn cfg.laws cfg.atLast cfg.fin cfg.size cfg.side past high high' exA.pure exB.pure
      exA.env exB.env key k bill.dest.seen ((exA.sides exB cfg past).receiver bill.dest.seen) old west)
  exact (west.no r.kind).elim

theorem bothMoving (payload : (N.data v₁.tag).extras=val')
    (other : WithPanel F B C₁ u i' j' σ r' q' f' c' h₀ β' e' α' ℓ₁ a₃ v₁ w' o' P₀ a' b' U')
    (west : West (S.X.atKey key') S.B h₀ β' (j'-i':Int) (S.F.lev K.n).L
      (High.cut (fromGap R.letter u i') 0 (j'-i':Int))) :
    HighPair.Direct F S (desk F B table ν) u i' j' slack (S.read h₀) ∨
      (Retains F S (desk F B table ν) t u i i' j j' ∧
        Kin F B C₁ P₀ w w' o o' t u a a' b b' i i' j j' h₀ y ∧
        (Boundary.Key W w' a' ∨ π.plain h₀=true ∨ val=val')) := by
  rcases bill.bid with ⟨_,base⟩|⟨ρ,r,q,f,c,β,e,α,ℓ₀,a₂,v₀,U,a₄,v₂,key,veto,one,stamp,safe,auth,bid,tagged⟩
  · exact (base.fixed.no other.west.2).elim
  obtain ⟨_,_,high⟩ := exA.present
  obtain ⟨_,_,high'⟩ := exB.present
  have win := exA.sides exB cfg past
  have age := stamp.age
  have pos := ρ.pos
  rw [show ρ.q.toNat=q by have := one.exact;omega] at age
  obtain ⟨_,known⟩ := one.positive high.fit cfg.sc cfg.size cfg.grid bill.dest.seen stamp.outlet age
  have far := one.deep;have := B.size
  have next := stamp.moved win (exA.limited cfg.size.toFits)
    (r':=r+j'-j) (by omega)
  obtain ⟨same,fixed,last⟩ := other.identity cfg.size next.sight
    (by have := other.deep;have := σ.size;have := B.wide;have := ρ.size;omega)
  have eq : q'=q := by have h := other.exact;have := one.exact;rw [same] at h;omega
  subst q'
  have peer := Rightward.aligned other.toView cfg.size other.deep next
  have age' := peer.age
  rw [show σ.q.toNat=q by have := other.exact;omega] at age'
  have done := advance one other known cfg.laws cfg.atLast cfg.fin cfg.size cfg.ctrl past high high'
    exA.pure exB.pure cfg.sc cfg.side cfg.grid exA.env exB.env safe auth peer.outlet age'
    (win.receiver bill.dest.seen) bid (commonKey west key)
  apply Or.imp_right _ done
  rintro ⟨ret,kin,read⟩
  refine ⟨ret,kin,.inr (Or.imp_right (fun eq => ?_) read)⟩
  rw [←tagged,←payload,eq]

end
end GSH.Meetings
