module

public import GSH.Mixed.Geom.ShoreRoad

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture

open Journal
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {path path' : Recall.Line} {z₃ z₄ : V}
    {hist hist' : Start p M V} {cache cache' : Stored p M V}
    {r₃' : Nat} {G : Board K H (Record D M V b Aux) g.d}


namespace MatchedLinks
variable (h : MatchedLinks F₀ S G (erase log) (erase log') q q' j j' k)
    (pending : Pending log q) (pending' : Pending log' q')
    (one : Shore F₀ log q r₁) (two : Shore F₀ log' q' r₂)
include h pending pending'


include one two

theorem lineUp : r₁+j'=r₂+j := by
  have route := h.roads pending pending' one two
  have eq := route.step 499
  rw [one.travel,two.travel] at eq
  have := (h.start pending pending').1
  omega

theorem parted : Parted F₀ log log' (j+k) (j'+k) r₁ r₂ := by
  have := h.lineUp pending pending' one two
  have := one.low;have := two.low;have := h.charge;have := h.charge'
  refine ⟨h.joint,by omega,by omega,by omega,one.reached,two.reached,?_⟩
  intro i pos
  have := (F₀.changed log).next_adv q;have := (F₀.changed log').next_adv q'
  have := one.after;have := two.after
  exact iff_of_false (pending _ (by omega)) (pending' _ (by omega))

theorem horizon (old : Frontier E₁ log q) (new : Frontier E₁ log' q')
    (west : EchoTable.before F₀ log q=EchoTable.before F₀ log' q')
    (small : b≤L) :
    Horizon E₁ log log' q q' j j' (j+k) (j'+k) r₁ r₂ :=
  ⟨old,new,h.seals,h.split,h.phase,west,pending,pending',(h.start pending pending').1,
    h.roads pending pending' one two,h.parted pending pending' one two,
    h.lineUp pending pending' one two,one.after,one.blockAt,small⟩

theorem following (late : (F₀.changed log).next q≤i) (early : i<r₁)
    (eq : i+j'=i'+j) (att : Attend (F₀.changed log) i) :
    Retains F₀ S G (erase log) (erase log') i i' j j' := by
  have a : (F₀.changed log).next q=(F₀.line (erase log)).next q :=
    (pending.after _).successor (Nat.le_refl q)
  have b : (F₀.changed log').next q'=(F₀.line (erase log')).next q' :=
    (pending'.after _).successor (Nat.le_refl q')
  have next := (h.start pending pending').1
  have aligned := h.lineUp pending pending' one two
  have att' := (h.roads pending pending' one two).move (i':=i') late (by omega) att
  refine h.later i i' (by omega) (by omega) eq att.alive.2 att'.alive.2 ?_ ?_
  · exact Nat.le_trans ((F₀.line (erase log)).ordered s.δ (Nat.le_of_lt early)) one.high
  exact Nat.le_trans ((F₀.line (erase log')).ordered s.δ (by omega)) two.high

end MatchedLinks
end
end GSH.Relocation


