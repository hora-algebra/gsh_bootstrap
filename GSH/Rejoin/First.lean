module

public import GSH.Rejoin.Ground

@[expose] public section

/-! Agreement at the first site. This includes cases where a
request lies beyond the last site. -/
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

theorem clear (ok : F.highOK S t i) (G : Board K H Y g.d) :
    F.clearance S G t i=(F.steady S G t i).command.2 := by
  unfold Almanac.clearance
  rw [data ok]

theorem firstAt (h : Boundary.Suffix F t u j j')
    (ok : F.highOK S t i) (ok' : F.highOK S u i')
    (l : Ground F t i j y d) (l' : Ground F u i' j' y d₁)
    (cmd : (F.steady S G t i).command=(F.steady S G u i').command)
    (st : Starts F S G t u i i' j j') :
    F.firstAt S G t i+j'=F.firstAt S G u i'+j := by
  unfold Almanac.firstAt Almanac.requestAt
  rw [clear ok,clear ok',cmd]
  have a : s.δ+400*s.R≤Almanac.extra s (F.steady S G u i').command.2 :=
    Nat.le_add_right _ _
  rcases st with ⟨no,no'⟩|⟨yes,eq⟩
  · rw [defaultAt ok no,defaultAt ok' no',l.pick h.ha,l'.pick h.hb]
    have := l.phase;have := l'.phase;have := l.early
    exact picked h (by omega) (by omega)
  · exact picked h (by omega) (by omega)

open Assimilation

structure Retains (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t u : Tape A M Y g.d) (i i' j j' : Nat) : Prop where
  sum : total F t i=total F u i'
  signal : (F.steady S G t i).command=(F.steady S G u i').command
  amount : (F.steady S G t i).amount=(F.steady S G u i').amount
  time : (F.line t).next i+j'=(F.line u).next i'+j
  first : F.firstAt S G t i+j'=F.firstAt S G u i'+j
  both : F.okHigh S G t i ↔ F.okHigh S G u i'

theorem Retains.anchor (a₁ : Retains F S G t u i i' j j') (ok : F.okHigh S G t i) :
    F.anchor S G t i+j'=F.anchor S G u i'+j := by
  rw [Almanac.anchor,Almanac.anchor,ite_eq_left ok,ite_eq_left (a₁.both.mp ok)]
  exact a₁.first

def Settled (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t u : Tape A M Y g.d) (i i' j j' : Nat) (goal : Call p M V) :=
  Station.payment (T:=T) goal none (total F u i') (F.steady S G u i') ∨
  Retains F S G t u i i' j j'

theorem settled (h : Boundary.Suffix F t u j j')
    (joint : Joined F S t u i i' j j')
    (l : Ground F t i j y d) (l' : Ground F u i' j' y d₁)
    (result : Assimilation.Result F S G φ t u i i' goal)
    (starts : (F.steady S G u i').start.bind (some ∘ φ)=(F.steady S G t i).start →
      Starts F S G t u i i' j j') :
    Settled F S G t u i i' j j' goal := by
  rcases result with done | ⟨sum,eq⟩
  · exact .inl done
  have ok := joint.known.active
  have ok' := joint.other.active
  have cmd : (F.steady S G t i).command=(F.steady S G u i').command :=
    (congrArg Steady.command eq).symm
  have next := joint.past
  have meet := firstAt h ok ok' l l' cmd (starts (congrArg Steady.start eq))
  refine .inr ⟨sum,cmd,(congrArg Steady.amount eq).symm,next,meet,?_⟩
  unfold Almanac.okHigh
  exact ⟨fun v => ⟨ok',by have := v.2;omega⟩,fun v => ⟨ok,by have := v.2;omega⟩⟩

end
end GSH.Rejoin
