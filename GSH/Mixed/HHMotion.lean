module

public import GSH.Mixed.HHForward

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace Routes
variable {P Q : Line} {goal : Aim}
variable (e : Routes P Q r r')
include e

theorem onward (after : r≤k) (same : k+r'=k'+r) (n : Nat) :
    P.chart.step k n+r'=Q.chart.step k' n+r := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le after
  rw [show k'=r'+b by omega]
  exact e.steps b n

theorem capAt (after : r≤k) (same : k+r'=k'+r) (eq : h₀+r'=h₁+r)
    (live : h₀≤P.bound) (f : P.Fewer k m h₀) :
    Q.Fewer k' m h₁ := by
  have := (P.fewer_iff live).mp f
  have := e.stops
  have := e.onward after same m
  exact (Q.fewer_iff (by omega)).mpr (by omega)

theorem pay (pos : 0<d) (sight : SiteAlignment P Q r r')
    (after : r≤k) (same : k+r'=k'+r) (eq : h₀+r'=h₁+r) (a : Attend P k)
    (f : goal.Moves P d k h₀) : goal.Moves Q d k' h₁ := by
  have new := (e.move after same a).alive
  have := f.1
  refine ⟨by omega,new,?_,fun n cap => e.capAt after same eq (Nat.le_of_lt f.site.1)
    (f.2.2.2 n cap)⟩
  have y := f.2.2.1
  cases p₀ : goal.target with
  | terminal => exact (f.open p₀).elim
  | orbit n =>
    rw [p₀] at y
    have := e.onward after same n
    have := e.stops
    have := y.1
    have := y.2.2
    exact ⟨by omega,new.2,by omega⟩
  | general n m =>
    rw [p₀] at y
    have z : k≤P.chart.step k n := P.chart.order_time (Nat.zero_le _) k
    exact ⟨new.2,sight.name pos (Nat.le_trans after z) (e.onward after same n) eq y.2⟩

theorem finalAt (after : r≤k) (same : k+r'=k'+r) (a : Attend P k)
    (f : goal.Closes P k) : goal.Closes Q k' :=
  ⟨f.1,fun _ n cap => e.capAt after same e.stops (Nat.le_refl _) (f.2 a.alive n cap)⟩
end Routes


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h

theorem pay {goal : Aim} (a : Attend (F.changed w) k)
    (e : PairAt q q' j j' k k') (later : q<k)
    (f : goal.Moves (F.changed w) s.δ k h₀) :
    ∃ h₁, PairAt q q' j j' h₀ h₁ ∧ goal.Moves (F.changed v) s.δ k' h₁ := by
  have t := h.horizon.old.here.separated a later
  have same := (e.later later).2
  have := h.horizon.root
  have := f.1
  let x := (F.changed v).next q'+(h₀-(F.changed w).next q)
  have eq : h₀+j'=x+j := by unfold x;omega
  exact ⟨x,h.step (by omega) eq,h.horizon.roads.pay (F.measured _ h.horizon.old.ok).pos
    (h.horizon.sight h.suffix h.distant) t (by omega) (by omega) a f⟩


end HHSeam
end
end GSH.Mixed.Cold
