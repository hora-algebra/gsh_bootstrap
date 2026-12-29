module

public import GSH.Mixed.Geom.Admission

@[expose] public section

/-! Emergency replacement preserves the choice of commands,
including the left's extra onset bit. -/
set_option autoImplicit false
namespace GSH.Startup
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


variable {χ : Circuit γ C₀ N}

def Approved (seat : Seated W F₀ B) (w : Word A)
    (o₀ : Run A → Prior → Record D M V b Aux) (window origin : Nat)
    (t₀ : Program A M V D b Aux g.d) (p₀ : WellFormed L t₀)
    (path : Path (F₀.line t₀)) (costs slack j q : Nat) (post : Option Nat)
    (D₀ : Dispatch.Clock D lamp₀) (C₁ : Wiring.Harness C₀ π)
    (family : High.Family K.n) (y : Int) (ρ : CountClock.Pitch π) (f : High.Line A)
    (r : Nat) (G : Run A) :=
  let i := path.time j
  let zone := line R.letter (letters t₀)
  let good := plainAt T R t₀
  let z := F₀.zeta t₀ i
  let left := basePoint R G origin i
  let m := G.count R
  B.Harbor zone good i ρ f y r left m ∧ S.Shape (High.shift zone i) z family ∧ (
    (Circuit.covers S family i y ∧ Circuit.Inner S family zone f i ∧ 30*N.s.C≤m ∧
     ∀ (anchors : Dispatch.Lists p) (input output : V) (action : HAction p M V)
       (O : Option (Terminal.Survey A)) (assign : S.tag → Int → Int → Z),
      Granted seat w o₀ window origin t₀ p₀ path costs slack j q post anchors
        (liftedMask W w o₀ T t₀ G) (deepSpan s y r) input output action D₀ 0
        (fun name => B.Lifted C₁ zone good ρ f i z r left m name (B.display O z) assign)) ∨
    (ρ.q≤γ.Q ∧ B.Spent (j:=ρ) i r m ∧
     ∀ (anchors : Dispatch.Lists p) (input output : V) (action : HAction p M V)
       (bit : Bool) (screen : Grid) (O : Option (Terminal.Survey A)),
      ∃ role k, Circuit.format S family zone f i role ρ.q k ∧
        Granted seat w o₀ window origin t₀ p₀ path costs slack j q post anchors
          (extraMask W w o₀ T t₀ origin G) (nearSpan S i) input output action D₀ 0
          (fun name => Rejoin.Backup B bit zone good screen ρ f i z r left m k role name
             (B.display O z))))



namespace Allowance
variable (fee : Allowance B W s costs slack)
    (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
include fee sel

variable (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin (path.time j))
include seat lane


theorem approve
    (land : Landing F₀ B W w t₀ origin (path.time j) y ρ f r G)
    (stock : EmergencyBit B C₁ D₀ (line R.letter (letters t₀)) (plainAt T R t₀)
      (path.time j) (F₀.zeta t₀ (path.time j)) s.δ family ρ f y r
      (basePoint R G origin (path.time j)) (G.count R)) :
    Approved seat w o₀ window origin t₀ p₀ path costs slack j q post D₀ C₁
      family y ρ f r G := by
  obtain ⟨harbor,shape,more⟩ := stock
  refine ⟨harbor,shape,?_⟩
  rcases more with ⟨cover,inner,big,get⟩|⟨small,spent,get⟩
  · left
    refine ⟨cover,inner,big,?_⟩
    intro anchors input output action O assign
    obtain ⟨_,_,job,res⟩ := fee.deep sel (p₀:=p₀) land D₀ anchors
      (liftedMask W w o₀ T t₀ G) input output action
    apply res.grant lane (get job O assign) (Int.le_refl _)
    exact fun _ _ hit => seat.lifted_ready lane fee.depth land hit
  right
  refine ⟨small,spent,?_⟩
  intro anchors input output action bit screen O
  obtain ⟨_,_,job,res⟩ := fee.near sel (p₀:=p₀) D₀ anchors
    (extraMask W w o₀ T t₀ origin G) input output action
  obtain ⟨role,k,format,spare⟩ := get bit job screen O
  refine ⟨role,k,format,?_⟩
  apply res.grant lane spare (Int.le_refl _)
  exact fun _ _ hit => seat.backup_ready lane fee.margin land small hit

end Allowance
end
end GSH.Startup
