module

public import GSH.Delivery.Permit

@[expose] public section

/-! An actual short backup carries the declaration about its
earlier onset, and a full short-period signature in the last
part of the common unmarked word. -/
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

theorem stamp (kind : (S.F.info h₀).1=role)
    (mode : Circuit.format S family (line R.letter (letters t)) f i role ρ.q mc)
    (stamp₀ : ∀ b : Short γ.Q ρ.q f, (own C₀ h₀).atPhase b.typeOf (b.phase j))
    (s₀ : Short γ.Q ρ.q f) :
    Grade C₀ h₀ j mc := by
  refine ⟨ρ.q,f,s₀,stamp₀ _,?_⟩
  rw [kind]
  exact mode.imp And.right And.right

theorem written (size : Stage F B W)
    (harbor : B.Harbor (line R.letter (letters t)) (plainAt T R t) i ρ f x r ℓ₀ m₀)
    (bid : S.Far key veto display (line R.letter (letters t)) i β mc role h₀
      (j-i:Int) (j-i:Int) y)
    (mode : Circuit.format S family (line R.letter (letters t)) f i role ρ.q mc)
    (shape : S.Shape (fromGap R.letter t i) β family)
    (value : sentBit C₀ h₀=Rejoin.bit S R t i r q f)
    (eq : (q:Int)=ρ.q)
    (view : ShortView F B t j h₀ y ρ f r) :
    Written C₀ R t i j h₀ := by
  have fmt : Circuit.format S family (line R.letter (letters t)) f i
      (S.F.info h₀).1 ρ.q mc := bid.kind.symm ▸ mode
  have declare₀ := declare size.toFits view.sight eq shape fmt value
  have valid : Short γ.Q q f := eq.symm ▸ view.real.small
  have stamp₀ : (own C₀ h₀).atPhase valid.typeOf (valid.phase j) := by
    have cast : (q:Int)=ρ.q := eq
    have e := view.phase
    revert valid
    generalize (q:Int)=k at cast ⊢
    subst k;exact fun _ => e
  have far : 10000*S.width<(j-i:Int) := S.B.extraLong bid.west.1 (by
    intro fam
    change (S.F.info h₀).1≠_
    rcases fmt with ⟨_,v,_⟩|⟨_,v,_⟩ <;> simp [v])
  have := size.sizes.short
  have := γ.qp;have := ρ.pos
  have := B.size;have := B.wide
  have := harbor.onset
  have := view.sight.long
  have := S.width_bounds
  let k := i+(400*S.width).toNat
  have pos : (k:Int)=i+Periods.cutoff S := by unfold k Periods.cutoff;omega
  have run := clean_section size.toFits harbor.spell eq.symm (k:=k)
    (by unfold gate at *;unfold Periods.cutoff at *;omega) (j:=j) (by omega)
  exact ⟨⟨q,f,declare₀,valid,stamp₀⟩,q,f,k,declare₀,run,by unfold k;omega,
    by have := view.real.small.small;omega,by omega,by unfold Periods.cutoff at *;omega⟩
end
end GSH.Delivery
