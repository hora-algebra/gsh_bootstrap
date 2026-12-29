module

public import GSH.Mixed.Geom.DayWitness
public import GSH.Relocation.Cost
public import GSH.Later.Agreement

@[expose] public section

set_option autoImplicit false
namespace GSH.Follow
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y : Int}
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

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}
variable {U' : Panel W w' T u} {Z₀ : Panel W w T t} {Z₁ : Panel W w' T u}


open GSH.Incidence GSH.Beacon
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ t₁ t₂ : Incidence.Program A M V D b Aux g.d}
    {o₀ o₁ : Run A → Prior → Record D M V b Aux}
    {l l' d₀ : Nat} {G : Board K H Y g.d}
    {a₁ a₂ : PortRef A M V D b Aux g.d}
    {w₀ : Journal A M (Record D M V b Aux) g.d}
    {table₀ : Record D M V b Aux → Intervals.Table s S}
variable {u' : Tape A M Y g.d} {log : Journal A M Y g.d}

variable {t₃ t₄ : Incidence.Program A M V D b Aux g.d} {u₂ u₃ : Tape A M Y g.d}
    {fore aft i₂ q₂ m : Nat}


structure ShiftedDay (F : Almanac T R s C L Y) (t u u' u₂ u₃ : Tape A M Y g.d)
    (i i' j j' q q' k n m i₂ q₂ fore aft : Nat) : Prop where
  day : DayPair F t u u' i i' j j' q q' k
  change : Relocation.Link F u' u₂ u₃ n m i i₂ fore aft
  left : 12≤fore
  bound : i≤q
  limit : (F.line u').clock s.δ q+100*s.δ≤(F.line u').clock s.δ i+aft*s.δ
  pay : q+m=q₂+n

namespace ShiftedDay
variable (h : ShiftedDay F t u u' u₂ u₃ i i' j j' q q' k n m i₂ q₂ fore aft)
include h


theorem trim : ThroughPoint F u' u₂ q := h.change.through h.limit

theorem step : (F.line u').next i+m=(F.line u₃).next i₂+n := by
  obtain ⟨x,hi,_,cmp,_,cost⟩ := h.change.extend (q:=i) (Nat.le_add_right ..)
  have nx : (F.line u').next i≤x := by
    apply Nat.le_of_not_gt
    intro bad
    have := (F.measured u' h.change.old).cost_high (Nat.lt_trans hi cmp.live)
    have := (F.line u').ordered s.δ (Nat.le_of_lt bad)
    have := (F.line u').ordered s.δ h.bound
    have := h.limit
    omega
  rw [(cmp.next (i:=i) (.inl rfl)).eq nx]
  exact h.change.past.next h.change.pos (h.change.long (by have := h.left;omega))

theorem far (lt : i₂<l) :
    m+12*s.δ≤l := Nat.le_trans (h.change.edge h.left) (Nat.le_of_lt lt)

theorem transfer {a : Nat} (pos : a+m=l+n) (early : i₂≤l)
    (later : l≤q₂) (yes : Alive (F.line u₃) l) : Alive (F.line u') a := by
  have := h.change.pos
  have := h.pay
  have := h.limit
  have := (F.line u').ordered s.δ (show a≤q by omega)
  obtain ⟨live,_,site⟩ := h.change.live (by have:=h.left;omega) pos (by omega) (by omega)
  exact ⟨live,site.trans yes.2⟩

theorem base {a : Nat} (pos : a+m=l+n) (early : i₂≤l) : n+12*s.δ≤a := by
  have := h.change.pos
  have := h.change.long h.left
  omega

end ShiftedDay
end
end GSH.Follow
