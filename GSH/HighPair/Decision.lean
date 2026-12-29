module

public import GSH.Departing.Direct

@[expose] public section

/-! A direct answer specifies the effect and points to the
site chosen on the right side. -/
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
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites

def frontAt (s : GSH.Sites.Scale) (goal : Call p M V) (j : Nat) :=
  GSH.Sites.front s j (Dispatch.bit s goal.2)

structure Direct (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t : Tape A M Y g.d) (i j slack : Nat) (goal : Call p M V) : Prop where
  active : F.highOK S t i
  paid : ∃ tag, Station.payment (T:=T) goal tag (total F t i) (F.steady S G t i)
  first : ∃ k, j≤k+slack ∧ k≤j+slack ∧
    F.firstAt S G t i=(F.line t).pick (frontAt s goal k)

def Verdict (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t u : Tape A M Y g.d) (i i' j j' slack : Nat) (goal : Call p M V) :=
  Direct F S G u i' j' slack goal ∨ Retains F S G t u i i' j j'

theorem request (ok : F.highOK S t i) (cmd : (F.steady S G t i).command=goal) :
    F.firstAt S G t i=(F.line t).pick (F.whereAt S G t i+Almanac.extra s goal.2) := by
  rw [Almanac.firstAt,Almanac.requestAt,Rejoin.clear ok,cmd]

theorem add_front (s : GSH.Sites.Scale) (goal : Call p M V) (k : Nat) :
    k+Almanac.extra s goal.2=frontAt s goal k := by
  unfold Almanac.extra frontAt GSH.Sites.front Dispatch.bit
  omega

theorem undelayed (a : Directed F S G t i j x₃ goal) (room : x₃≤slack) :
    Direct F S G t i j slack goal := by
  obtain ⟨tag,k⟩ := a.paid
  exact ⟨a.active,a.paid,_,Nat.le_trans a.lo (Nat.add_le_add_left room _),
    Nat.le_trans a.hi (Nat.add_le_add_left room _),by rw [request a.active k.1,add_front]⟩

theorem delayed (m : Ground F t i j y d) (ok : F.highOK S t i)
    (low : -(slack:Int)≤y) (high : y≤slack)
    (delivered : Station.payment (T:=T) goal none (total F t i) (F.steady S G t i)) :
    Direct F S G t i j slack goal := by
  have := m.phase
  refine ⟨ok,⟨_,delivered⟩,(F.chart t).scalar i+d,by omega,by omega,?_⟩
  rw [request ok delivered.1,defaultAt ok delivered.2.1,m.pick ok.1,add_front]

theorem verified (m : Ground F u i' j' y d) (ok : F.highOK S u i')
    (low : -(slack:Int)≤y) (high : y≤slack)
    (settled : Settled F S G t u i i' j j' goal) :
    Verdict F S G t u i i' j j' slack goal :=
  settled.imp_left (delayed m ok low high)

theorem Direct.pick (answer : Direct F S G t i j slack goal)
    (clear : (F.line t).Clear (frontAt s goal j) slack) :
    F.firstAt S G t i=(F.line t).pick (frontAt s goal j) := by
  obtain ⟨k,l,h,w⟩ := answer.first
  rw [w]
  exact (clear.move (by unfold frontAt GSH.Sites.front;omega)
    (by unfold frontAt GSH.Sites.front;omega)).symm

end
end GSH.HighPair
