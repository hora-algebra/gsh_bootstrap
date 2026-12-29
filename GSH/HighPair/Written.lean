module

public import GSH.Rejoin.Flag
public import GSH.Mixed.Geom.Portage

@[expose] public section

/-! The sender can keep the exact eligibility bit through
the cut. In particular no changed short period can spuriously
authorize an outer placement. -/
set_option autoImplicit false
namespace GSH.HighPair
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
open Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites

structure Common (T : Action A M V) (R : Raw A g) (t u : Tape A M Y g.d) (i j : Nat) : Prop where
  word : ∀ z : Int, i≤z → z<j → line R.letter (letters t) z=line R.letter (letters u) z
  before : Clear T R t i j
  after : Clear T R u i j

namespace Common
variable (h : Common T R t u i j)
include h

theorem symm : Common T R u t i j := ⟨fun z l a => (h.word z l a).symm,h.after,h.before⟩

theorem run (hit : CleanRun T R t k j q f) (left : i≤k) : CleanRun T R u k j q f := by
  refine ⟨hit.least,hit.small,fun x lo hi => ?_⟩
  apply Prod.ext
  · change (signal T R.letter u x).1=f x
    rw [signal_label,←h.word x (by omega) (by omega),hit.label lo hi]
  exact h.after x (by omega) hi

theorem permit (long : i+Periods.cutoff S≤j) :
    Periods.Permit S t R i j q f ↔ Periods.Permit S u R i j q f := by
  refine and_congr ⟨fun a => h.run a (by omega),fun a => h.symm.run a (by omega)⟩
    (Periods.equivalent ?_ (fun _ _ _ => rfl))
  intro x lo hi
  exact h.word _ (by omega) (by omega)

theorem declared (long : i+Periods.cutoff S≤j)
    (d : Declares C₀ R t i j q f h₀) : Declares C₀ R u i j q f h₀ := by
  refine ⟨d.value.trans ?_,d.legal⟩
  unfold Rejoin.bit
  rw [h.permit long]

end Common

structure Written (C₀ : Equipment S D γ.Q) (R : Raw A g) (t : Tape A M Y g.d)
    (i j : Nat) (h₀ : S.tag) : Prop extends Flag C₀ R t i j h₀ where
  spell : ∃ q f k, Declares C₀ R t i j q f h₀ ∧ CleanRun T R t k j q f ∧
    i≤k ∧ (q:Int)≤γ.Q ∧ i+Periods.cutoff S≤k ∧ (k:Int)+2*γ.Q≤j

namespace Written
variable (h : Written C₀ R t i j h₀)
include h

theorem prior (w : Common T R t u i j) : Written C₀ R u i j h₀ := by
  obtain ⟨q,f,k,talk,run,m,_,lo,hi⟩ := h.spell
  have long : i+Periods.cutoff S≤j := by have := γ.qp;omega
  obtain ⟨v,line,check,s₀,e⟩ := h.given
  exact ⟨⟨v,line,w.declared long check,s₀,e⟩,q,f,k,w.declared long talk,
    w.run run m,m,by omega,lo,hi⟩

theorem inner (a₁ : Finding F B t i r q f c) (last : j≤r)
    (tiny : a₁.tone.q≤γ.Q)
    (lit : (reply F B t i r c).extra=true) :
    (S.F.info h₀).1≠.outer := by
  obtain ⟨p,g,k,claim,run,_,small,lo,hi⟩ := h.spell
  have yes := (a₁.gate.mp lit).2.1
  change (q:Int)≤γ.Q at tiny
  obtain ⟨rfl,rfl⟩ := run.overlap yes (by have := Periods.limits S;omega)
  exact claim.inner a₁ last lit

end Written

end
end GSH.HighPair
