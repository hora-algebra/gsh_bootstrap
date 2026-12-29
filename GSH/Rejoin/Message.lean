module

public import GSH.Rejoin.First

@[expose] public section

/-! The menu can be set before naming the actual angles. Only
the break detected from the known initial gap is used. -/
set_option autoImplicit false
namespace GSH.Rejoin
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

def Message (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i : Nat) (v : Terminal.Survey A) :=
  ∃ r q f c, Finding F B t i r q f c ∧ reply F B t i r c=v

def packet (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i : Nat) :=
  if h : ∃ v, Message F B t i v then some (Classical.choose h) else none

theorem message (a₁ : Finding F B t i r q f c) :
    packet F B t i=some (reply F B t i r c) := by
  have h : ∃ v, Message F B t i v := ⟨_,_,_,_,_,a₁,rfl⟩
  unfold packet
  rw [dite_eq_left h]
  obtain ⟨r',q',f',c',a₂,eq⟩ := Classical.choose_spec h
  have hc := Option.some.inj (a₂.chosen.symm.trans a₁.chosen)
  subst c'
  have eqp := a₂.pitch.symm.trans a₁.pitch
  subst q'
  have e : r'=r := (a₂.hit.run.departure (i:=i) rfl).unique (a₁.hit.run.departure rfl)
  subst r'
  exact congrArg some eq.symm

def Sheet (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i : Nat) := B.display (packet F B t i) (F.zeta t i)

def Accepts (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t u : Tape A M Y g.d) (i i' : Nat) (goal : Call p M V) :=
  ∀ φ : H → H, (G.calls u i').redirect (some ∘ φ)=G.calls t i →
    Assimilation.Result F S G φ t u i i' goal

structure Environment (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) (W : Control R)
    (t : Tape A M Y g.d) (i j : Nat)
    (w : Word A) (b : Nat) (o : Run A → Prior → Y) : Prop where
  script : Script B t table W o w
  free : ((desk F B table ν).calls t i).mark=none
  lit : LitSuffix T W w b o t
  seam : W.coord w b=j

end
end GSH.Rejoin
