module

public import GSH.Mixed.Geom.DayPair
public import GSH.Later.Signs

@[expose] public section

/-! The registered high signs on the donor's original seeing. -/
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

namespace DayPair
variable (h : DayPair F t u u' i i' j j' q q' k)
include h

theorem high (B : Circuit γ C₀ N) (table : Y → Intervals.Table s S) (ν : Int)
    (prompt : F.Prompt S (desk F B table ν))
    (text : u'=Journal.erase log) (ready : Attend (F.changed log) i)
    (pending : Pending log i) (att : Attend (F.changed log) l) (lt : i<l) (end₀ : l<q) :
    ∃ l', Alive (F.line t) l' ∧ i'<l' ∧ l'<q' ∧ l'+j=l+j' ∧
      Beacon.distance ((F.line t).clock s.δ i') ((F.line t).clock s.δ l') (k*s.δ) ∧
      ColumnsAt a₀ ((j:Int)-j') (F.highColumnAt S (desk F B table ν) a₀ t l')
        (F.highColumnAt S (desk F B table ν) a₀ u' l) ∧
      ColumnsAt a₀ ((j:Int)-j') (F.highColumn S (desk F B table ν) t l')
        (F.highColumn S (desk F B table ν) u' l) := by
  have lower := h.before text ready pending att lt
  have yes : Alive (F.line u') l := by rw [text]; exact att.alive
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show j≤l by omega)
  have site := h.day yes (by omega)
  have early : i'<j'+n := by have:=h.early;have:=F.space.facts;omega
  have stop : j'+n<q' := by have := h.payment;omega
  obtain ⟨old,eq⟩ := h.old.steady prompt (Nat.le_of_lt stop) site.here
  have move := eq.trans (site.steady site.delay B table ν)
  have loc := GSH.Later.locations a₀ (i:=j'+n) (i':=j+n) (j:=j') (j':=j) (by omega)
  refine ⟨j'+n,old,early,stop,by omega,h.cost (Nat.le_of_lt early) (Nat.le_of_lt stop),?_⟩
  unfold Almanac.highColumnAt Almanac.highColumn
  rw [move]
  exact ⟨loc.2.column _,loc.1.column _⟩

end DayPair
end
end GSH.Follow

