module

public import GSH.Inscription.Issue
public import GSH.Later.Agreement
public import GSH.Later.Signs

@[expose] public section

set_option autoImplicit false
namespace GSH.Delivery
open GSH.Startup GSH.Rejoin GSH.Return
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
open GSH.Survey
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


variable {X : Type} {μ : Inscription.Labels C₀ X} {ξ : X} {h₀ : S.tag}
    {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}
    {seat : Seated W F₀ B} {a' b' i' j' : Nat}
open Assimilation

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}


variable {ξ' : X} {h₁ : S.tag} {board₀ : Board K H Y g.d}
open Mix.Residues

def Carries (μ₁ : Inscription.Labels C₀ (X × a₀.Point)) (h₀ : S.tag) (ξ : X)
    (i j : Nat) := μ₁.stamp h₀=(ξ,a₀.unit (j-i:Int))

theorem carries (yes : Issued seat C₁ table₀ ν μ₁ ξ assign w o₀ window origin t₀ p₀ path costs slack j q post anchors input output action D₀)
    (eq : W.coord w yes.pick.cut=j') :
    Carries μ₁ yes.pick.tag ξ (path.time j) j' := by
  subst j'
  unfold Carries
  rw [yes.phase,yes.pick.ink]

theorem aligned (a : Carries μ₁ h₀ ξ i j) (b : Carries μ₁ h₁ ξ' i' j') (eq : h₀=h₁) :
    ξ=ξ' ∧ EqAt a₀ (j'-j:Int) i i' := by
  subst h₁
  obtain ⟨e,d⟩ := Prod.mk.inj (Eq.trans (Eq.symm a) b)
  have same := (a₀.unit_eq ..).mp d
  have h := congr_sub (show (j:Int)%a₀.total=j%a₀.total from rfl) same
  rw [show (j:Int)-(j-i)=i by omega,show (j:Int)-(j'-i')=i'-(j'-j) by omega] at h
  exact ⟨e,h⟩

theorem anchorAt (out : Retains F S board₀ t u i i' j j')
    (pos : EqAt a₀ (j'-j:Int) i i') :
    EqAt a₀ (j'-j:Int) (F.anchor S board₀ t i) (F.anchor S board₀ u i') := by
  rw [Almanac.anchor,Almanac.anchor,out.both]
  split
  · exact (Later.locations _ out.first).1
  exact pos

theorem reduced {x y δ : Int} (pos : EqAt a₀ δ x y) :
    EqAt a₀ δ (x%a₀.total) (y%a₀.total) := by
  unfold EqAt
  rw [Int.emod_emod,pos]
  exact congr_sub (Int.emod_emod _ _).symm rfl

theorem signsAt (out : Retains F S board₀ t u i i' j j')
    (pos : EqAt a₀ (j'-j:Int) i i') :
    RowsAt a₀ (j'-j:Int) (F.highRowAt S board₀ a₀ t i) (F.highRowAt S board₀ a₀ u i') ∧
    ColumnsAt a₀ (j'-j:Int) (F.highColumnAt S board₀ a₀ t i) (F.highColumnAt S board₀ a₀ u i') := by
  unfold Almanac.highRowAt Almanac.highColumnAt
  rw [out.signal]
  exact ⟨(reduced (anchorAt out pos)).row _,(reduced pos).column _⟩

theorem signs (out : Retains F S board₀ t u i i' j j')
    (pos : EqAt a₀ (j'-j:Int) i i') :
    RowsAt a₀ (j'-j:Int) (F.highRow S board₀ t i) (F.highRow S board₀ u i') ∧
    ColumnsAt a₀ (j'-j:Int) (F.highColumn S board₀ t i) (F.highColumn S board₀ u i') := by
  unfold Almanac.highRow Almanac.highColumn
  rw [out.signal]
  exact ⟨(anchorAt out pos).row _,pos.column _⟩

end
end GSH.Delivery
