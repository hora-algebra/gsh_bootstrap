module

public import GSH.Inscription.Ordinary
public import GSH.Inscription.Backup
public import GSH.Inscription.Lifted
public import GSH.Delivery.Genuine
public import GSH.Delivery.Passage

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

theorem backupAt (size : Stage F B W) (ok : F.highOK S t i)
    (harbor : B.Harbor (line R.letter (letters t)) (plainAt T R t) i ρ f x r ℓ₀ m₀)
    (mode : Circuit.format S family (line R.letter (letters t)) f i role ρ.q mc)
    (shape : S.Shape (fromGap R.letter t i) (F.zeta t i) family)
    (eq : (q:Int)=ρ.q)
    (offer : Rejoin.BackupAt B μ ξ (Rejoin.bit S R t i r q f)
        (line R.letter (letters t)) (plainAt T R t) (F.grid t) ρ f i (F.zeta t i)
        r ℓ₀ m₀ mc role name (Sheet F B t i) slot j)
    (table : Y → Intervals.Table s S) (ν : Int) (C₁ : Harness C₀ π) :
    ∃ h₀ y, μ.stamp h₀=ξ ∧ S.read h₀=name ∧ Still F B C₁ table ν t i j h₀ y := by
  obtain ⟨key,h₀,y,veto,ink,label,bid,value,cover,entry,_,look,_⟩ := offer
  have target := naturalRight size.toFits ok bid
  have view : ShortView F B t j h₀ y ρ f r := ⟨look,cover,entry _⟩
  have grade := stamp bid.kind mode entry cover.small
  have sent := written size harbor bid mode shape value eq view
  have other : ∀ a, (S.F.info h₀).1≠.ordinary a := by
    intro a
    rw [bid.kind]
    rcases mode with ⟨_,e,_⟩|⟨_,e,_⟩ <;> simp [e]
  exact ⟨h₀,y,ink,bid.name.trans label,⟨target,reads bid,.inr (.inl ⟨other,grade.no,_,_,_,view⟩)⟩,
    .inr ⟨sent,key,veto,mc,role,bid,grade,_,_,_,view⟩⟩

theorem ordinaryAt (fit : Fits F B) (ok : F.highOK S t i)
    (reject : γ.reject π.d γ.m (line R.letter (letters t)) j)
    (offer : B.ordinaryAt μ ξ ((desk F B table ν).calls t i) name (line R.letter (letters t))
      (plainAt T R t) (F.grid t) i (F.zeta t i) family (Sheet F B t i) slot j ∧
      B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) j)
    (C₁ : Harness C₀ π) :
    ∃ h₀ y, μ.stamp h₀=ξ ∧ S.read h₀=name ∧ Still F B C₁ table ν t i j h₀ y := by
  obtain ⟨⟨h₀,y,veto,ink,bid,exam⟩,openAt⟩ := offer
  have old := bid
  obtain ⟨label,kind,_,_,_,west,sum,flag,right⟩ := bid
  have see (h : High.Line A) (eq : Same 0 (30*S.F.N) (fromGap R.letter t j) h) :
      S.G.right h₀ h y := by rw [←relative R t i j] at eq;exact (right h eq).1
  have side : Facing F B t i j h₀ (j-i:Int) y 0 :=
    ⟨west.1,sum,by simp;omega,still F B t i⟩
  have target := side.receives fit ok (see _ (fun _ _ _ => rfl)).1 flag
  have void : (own C₀ h₀).lamp=none := (C₀.guard.ordinary S.B (t:=h₀.1) kind).2
  have self : S.Real ((desk F B table ν).calls t i) (S.read h₀) (fromGap R.letter t i)
      (F.zeta t i) family veto (Sheet F B t i) h₀ (j-i:Int) y := by
    rw [label]
    exact old
  exact ⟨h₀,y,ink,label,⟨target,see,.inl ⟨⟨openAt,reject,void⟩,exam,_,kind⟩⟩,
    .inl ⟨family,veto,self,openAt.ban⟩⟩

theorem acceptAt (lane : InLane (F.actual t ha) W w o window origin i)
    (land : Landing F B W w t origin i x ρ f r G₀)
    (harbor : B.Harbor (line R.letter (letters t)) (plainAt T R t) i ρ f x r
      (basePoint R G₀ origin i) (G₀.count R))
    (shape : S.Shape (fromGap R.letter t i) (F.zeta t i) family)
    (cover : Circuit.covers S family i x)
    (inner : Circuit.Inner S family (line R.letter (letters t)) f i)
    (hit : B.LiftedAt μ ξ C₁ (line R.letter (letters t)) (plainAt T R t) ρ f i (F.zeta t i) r
      (basePoint R G₀ origin i) (G₀.count R) name (Sheet F B t i) assign slot (W.coord w a)) :
    ∃ h₀ β y e α a₂ v₀ v₂, μ.stamp h₀=ξ ∧ Accepted F B C₁ W w o t window origin i a x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂ := by
  obtain ⟨key,h₀,β,y,κ,α,e,a₂,v₀,v₂,veto,ink,value,bid,allow,move,sight⟩ := hit
  have := sight.long;have := B.wide;have := B.size
  refine ⟨h₀,β,y,e,α,a₂,v₀,v₂,ink,ha,lane,land,harbor,?_,⟨key,veto,value,bid⟩,⟨κ,allow⟩,move,sight⟩
  exact authorized land.fit.fits harbor shape cover inner land.pitch.symm (by omega)


end
end GSH.Delivery
