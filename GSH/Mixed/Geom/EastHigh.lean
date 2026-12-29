module

public import GSH.Mixed.Geom.EastAim
public import GSH.Mixed.Geom.EastLow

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

open GSH.Bidding
open Mixed.Cold.PortPack
variable {E₁ : Ledger F₀}


namespace EastTrail
variable (h : EastTrail F₀ t₀ t₁ t₂ t₃ t₄ i' j j' n m k)
include h


theorem settled (B : Circuit γ C₀ N) (table : Record D M V b Aux → Intervals.Table s S)
    (ν : Int) (prompt : F₀.Prompt S (desk F₀ B table ν))
    (text : t₄=Journal.erase w₀)
    (late : m+12*s.δ≤l)
    (yes : Attend (F₀.changed w₀) l)
    (fee : PortPack.close F₀ w₀ k m l) :
    ∃ v, PortPack.raw F₀ t₀ k i' v ∧
      ColumnsAt a₀ ((j:Int)-j'+m-n)
        (F₀.highColumnAt S (desk F₀ B table ν) a₀ t₀ v)
        (F₀.highColumnAt S (desk F₀ B table ν) a₀ t₄ l) := by
  have lo : m+s.δ+250*s.R<l := by
    have := F₀.space.facts
    have := F₀.space.large
    omega
  obtain ⟨d,pos,delay,live,tp,donor,cost⟩ := h.marks text lo yes.alive fee
  have site := (h.alive tp live delay).symm
  obtain ⟨old,eq⟩ := donor.steady prompt (Nat.le_refl _) site.here
  obtain ⟨_,moved⟩ := tp.steady prompt (Nat.le_refl _) live
  have transfer := (eq.trans (site.steady delay B table ν)).trans moved
  have ret := h.change.retains pos (by omega) B table ν
  have loc := GSH.Later.locations a₀ (i:=j'+d) (i':=l) (j:=j'+n) (j':=j+m) (by omega)
  rw [show ((j+m:Nat):Int)-(j'+n:Nat)=(j:Int)-j'+m-n by omega] at loc
  refine ⟨j'+d,⟨old,h.site_fee (Nat.le_add_right ..) cost⟩,?_⟩
  unfold Almanac.highColumnAt
  rw [transfer,ret.signal]
  exact loc.2.column _


theorem view (B : Circuit γ C₀ N) (table : Record D M V b Aux → Intervals.Table s S)
    (ν : Int) (prompt : F₀.Prompt S (desk F₀ B table ν))
    (voice : E₁.voice=F₀.voices a₀ prompt)
    (text : t₄=Journal.erase w₀)
    (r : Nat) (start : r≤m) (pending : Cold.Pending w₀ r)
    (long : 21≤E₁.times.near) :
    EastView E₁ w₀ t₀ m i' k ((j:Int)-j'+m-n) := by
  refine ⟨h.ready text,fun _ => h.future text,fun _ => h.raw text,?_⟩
  intro v _ yes close far
  have lo : m+12*s.δ≤v := by
    apply Nat.le_of_not_gt
    intro bad
    have := pending.short F₀ (h.ready text) start (j:=v) (by omega)
    omega
  rw [voice,←text]
  exact h.settled B table ν prompt text lo yes close

end EastTrail
end
end GSH.Follow
