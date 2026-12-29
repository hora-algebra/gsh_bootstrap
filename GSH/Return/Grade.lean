module

public import GSH.Return.Trial

@[expose] public section

/-! For a short unshifted backup the tag fixes the period used in
the west computation. The necklace records the exact small period. -/
set_option autoImplicit false
namespace GSH.Return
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

def Grade (C₀ : Equipment S D γ.Q) (h₀ : S.tag) (j : Nat) (mc : Int) :=
  ∃ q f, ∃ e : Short γ.Q q f, (own C₀ h₀).atPhase e.typeOf (e.phase j) ∧
    (((S.F.info h₀).1=.inner ∧ mc=q*K.τ) ∨
      ((S.F.info h₀).1=.outer ∧ mc=(S.F.lev K.n).L))

namespace Grade
variable (h : Grade C₀ h₀ j mc)
include h

theorem no : (S.F.info h₀).1≠.positive := by
  obtain ⟨_,_,_,_,⟨a,_⟩|⟨a,_⟩⟩ := h <;> simp [a]

theorem equal (k : Grade C₀ h₀ j' mc') : mc=mc' := by
  obtain ⟨q,f,e,stamp,kind⟩ := h
  obtain ⟨q',f',e',stamp',kind'⟩ := k
  have eq : e.entry j=e'.entry j' := Option.some.inj (stamp.symm.trans stamp')
  have sz := e.size e' (congrArg Prod.fst eq)
  rcases kind with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rw [a] at kind' <;> simp_all

end Grade

def Fixed (C₀ : Equipment S D γ.Q) (R : Raw A g) (t : Tape A M Y g.d) (i j : Nat)
    (h₀ : S.tag) :=
  (∃ family, (S.F.info h₀).1=.ordinary family ∧
    S.G.left h₀ (j-i:Int) (High.cut (fromGap R.letter t i) 0 (j-i:Int))) ∨
  (Written C₀ R t i j h₀ ∧ ∃ key mc, Grade C₀ h₀ j mc ∧
    West (S.X.atKey key) S.B h₀ (j-i:Int) (j-i:Int) mc
      (High.cut (fromGap R.letter t i) 0 (j-i:Int)))

namespace Fixed
variable (h : Fixed C₀ R t i j h₀)
include h

theorem flat : HighPair.Flat C₀ R t i j h₀ := by
  rcases h with o|⟨a,k,m,_,g⟩
  · exact .inl o
  exact .inr ⟨a,k,m,g⟩

theorem no : (S.F.info h₀).1≠.positive := by
  rcases h with ⟨_,a,_⟩|⟨_,_,_,a,_⟩
  · simp [a]
  exact a.no

theorem carried (comm : Common T R t u i j) (eq : High.cut (fromGap R.letter t i) 0 (j-i:Int)=
    High.cut (fromGap R.letter u i) 0 (j-i:Int)) :
    Fixed C₀ R u i j h₀ := by
  unfold Fixed;rw [←eq]
  exact h.imp_right (fun a => ⟨a.1.prior comm,a.2⟩)

end Fixed

def StaticBid (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int)
    (t : Tape A M Y g.d) (i j : Nat) (h₀ : S.tag) (y : Int) :=
  (∃ family veto, S.Real ((desk F B table ν).calls t i) (S.read h₀) (fromGap R.letter t i)
     (F.zeta t i) family veto (Sheet F B t i) h₀ (j-i:Int) y ∧
    B.restriction (line R.letter (letters t)) (plainAt T R t) (Circuit.threshold S) j) ∨
  (Written C₀ R t i j h₀ ∧ ∃ key veto mc role,
    S.Far key veto (Sheet F B t i) (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ (j-i:Int) (j-i:Int) y ∧
    Grade C₀ h₀ j mc ∧ ∃ ρ f ω, ShortView F B t j h₀ y ρ f ω)

namespace StaticBid
variable (h : StaticBid F B table ν t i j h₀ y)
include h

theorem fixed : Fixed C₀ R t i j h₀ := by
  rcases h with ⟨a,b,old,_⟩|⟨w,k,v,m,_,old,d,_⟩
  · exact .inl ⟨a,old.2.1,old.2.2.2.2.2.1⟩
  exact .inr ⟨w,k,m,d,old.west⟩

theorem settled (laws : Laws T)
    (size : Stage F B W) (short : L≤80*g.base)
    (l : Environment F B table ν W t i j w b o)
    (l' : Environment F B table ν W u i' j' w' b' o')
    (joint : Joined F S t u i i' j j') (meet : Boundary.Close F t u j j')
    (other : Fixed C₀ R u i' j' h₀) :
    Settled F S (desk F B table ν) t u i i' j j' (S.read h₀) := by
  rcases h with ⟨a,b,old,ban⟩|⟨w₀,k,v,m,_,old,d,_,_,_,view⟩
  · rcases other with ⟨_,_,left⟩|⟨_,_,_,_,left⟩
    · exact Rejoin.ordinary laws size short l l' joint meet old ban left
    exact (left.2.1 _ old.2.1).elim
  rcases other with ⟨_,eq,_⟩|⟨w₁,_,m',d',left⟩
  · exact (old.west.2.1 _ eq).elim
  have eq := d.equal d'
  subst m'
  exact Rejoin.standby laws size short l l' joint meet old view w₀.toFlag w₁.toFlag
    (commonKey left k)

end StaticBid
end
end GSH.Return
