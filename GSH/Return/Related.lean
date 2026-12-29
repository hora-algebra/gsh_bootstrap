module

public import GSH.Rightward.Compare

@[expose] public section

/-! Copy the calculation onto the genuine right continuation. At
the moment of an ordinary bid the terminal report may reach beyond the
next site. The display used for this bid must be copied separately. -/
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

structure Related (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (t u : Tape A M Y g.d) (i j : Nat) : Prop where
  fit : Fits F B
  smooth : F.SmoothCommon S t u i
  start : i≤j
  short : S.F.N+B.reach≤π.d
  bounded : ∀ {c r q f}, Finding F B t i r q f c → r≤j+shelter g
  same : ∀ k, k≤j+extent g B → observed T R t k=observed T R u k

theorem related (size : Stage F B W) (smooth : F.SmoothCommon S t u i)
    (lo : i≤j) (lit : LitSuffix T W w b o t) (eq : W.coord w b=j)
    (prior : SamePast t u (j+Trial.reach g))
    (room : viewedSpace s g C (extent g B)) :
    Related F B t u i j := by
  refine ⟨size.toFits,smooth,lo,by have := size.interval;omega,?_,?_⟩
  · intro c r q f a
    have := a.location size.interval
    have := Boundary.shorter lit a.hit.run.run (by omega)
    have := lit.light.1.fix (b+shelter g) (by omega) (Nat.le_refl _)
    omega
  intro k early
  exact prior.observed T R (by unfold viewedSpace at room;have := g.positive;omega)

namespace Related
variable (h : Related F B t u i j)
include h

theorem scan_eq : scan F B.early t i=scan F B.early u i :=
  (Startup.Reading F).input_eq _ _ _ (Nat.le_refl _) h.smooth

theorem calls (table : Y → Intervals.Table s S) (ν : Int) :
    (desk F B table ν).calls t i=(desk F B table ν).calls u i :=
  congrArg (policy g B.early table ν B.horizon_pos).decide h.scan_eq

theorem zeta : F.zeta t i=F.zeta u i := by rw [Almanac.zeta,Almanac.zeta,h.smooth.scalar]

theorem choice : tracks F B t i=tracks F B u i := by
  rw [tracks,tracks,h.scan_eq,Startup.probe,Startup.probe,h.zeta]

theorem foundAgain (a₁ : Finding F B t i r q f c) :
    Finding F B u i r q f c := by
  have := h.bounded a₁
  have := ample h.fit;have := S.F.toFrame.positive;have := B.high;have := B.wide
  have got : Detect F B u i r q f := by
    rw [Detect,Startup.probe,←h.zeta]
    have t₀ := a₁.hit.run
    refine ⟨a₁.hit.long,⟨t₀.run.least,t₀.run.small,?_⟩,t₀.long,?_⟩
    · intro z l e
      rw [←h.same z (by omega)]
      exact t₀.run.read z l e
    rw [←h.same r (by omega)]
    exact t₀.broken
  obtain ⟨c',v⟩ := finding h.smooth.ok' h.fit got
  have : c'=c := Option.some.inj (v.chosen.symm.trans (h.choice.symm.trans a₁.chosen))
  subst c'
  exact v

omit h in
theorem off (eq : tracks F B t i=none) : packet F B t i=none := by
  have no : ¬ ∃ v, Message F B t i v := by
    rintro ⟨_,_,_,_,_,yes,_⟩
    have := yes.chosen
    rw [eq] at this
    contradiction
  rw [packet,dite_eq_right no]

theorem sheet : Sheet F B t i=Sheet F B u i := by
  rw [Sheet,Sheet,h.zeta]
  cases e : tracks F B t i with
  | none => rw [off e,off (h.choice.symm.trans e)]
  | some c =>
    obtain ⟨r,f,yes⟩ := found h.smooth.ok h.fit e
    rw [message yes,message (h.foundAgain yes),reply,reply,datum,datum,h.scan_eq,h.zeta,
      Startup.span,Startup.span,h.smooth.scalar]

theorem words : Same 0 (j-(i:Int)+30*S.F.N)
    (fromGap R.letter t i) (fromGap R.letter u i) := by
  intro k lo hi
  have := ample h.fit;have := B.high;have := B.wide
  have a := congrArg Prod.fst (h.same ((i:Int)+k).toNat (by omega))
  change (Tape.signal T R.letter t _).1=(Tape.signal T R.letter u _).1 at a
  rw [signal_label,signal_label,Int.toNat_of_nonneg (by omega)] at a
  exact a

end Related
end
end GSH.Return
