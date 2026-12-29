module

public import GSH.Mixed.Rear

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


namespace Rear
variable (h : Rear E w v l l' r r' q q')
include h


theorem earlierClaim (pos : q≤i) (align : i+r'=i'+r)
    (near : m≤E.radius) (a₀ : F.Prior m w i j) :
    ∃ j', j+r'=j'+r ∧ F.Prior m v i' j' := by
  obtain ⟨le,a,b⟩ := a₀
  have low : r≤j := Nat.le_of_lt (h.contained pos (by omega))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le low
  have e : r+d+r'=r'+d+r := by omega
  have := h.offset (Nat.le_trans h.early pos) low align e
  exact ⟨_,e,by omega,(h.attend low e).mp a,by omega⟩

theorem arrived (pos : q≤i) (align : i+r'=i'+r)
    (k : F.RegularArrival w i) : F.RegularArrival v i' := by
  refine ⟨(h.attend (Nat.le_trans h.early pos) align).mp k.1,.inr ?_⟩
  have hi : r<i := h.contained pos (by omega)
  rcases k.2 with e|⟨j,b,u,z⟩
  · have le : (F.line (erase w)).pick 0≤r := Orbit.le h.prior
    omega
  have le : r≤j := by
    apply Nat.le_of_not_gt
    intro bad
    have f := h.deep
    have k := (F.changed w).ordered s.δ pos
    have n := (F.changed w).ordered s.δ (Nat.le_of_lt bad)
    have a := (F.measured _ h.ok).cost_high (p:=j) u.1
    rw [z] at a
    simp only [Almanac.changed,cost] at f k n
    have := (F.measured _ h.ok).pos
    omega

  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have e : r+d+r'=r'+d+r := by omega
  have t := h.suffix.next (h.map e) (by have := h.wide;omega)
  have := h.aligned
  exact ⟨r'+d,by omega,(h.attend le e).mp u,by omega⟩

theorem prev (pos : q≤i) (align : i+r'=i'+r)
    (a₀ : F.Prev w i j) : ∃ j', j+r'=j'+r ∧ F.Prev v i' j' := by
  obtain ⟨le,a,b⟩ := a₀
  have lo : q≤j := by
    apply Nat.le_of_not_gt
    intro bad
    have := Archive.before_visit h.visit bad
    have : block (F.changed w) q≤block (F.changed w) i := (F.changed w).label_mono pos
    omega
  have low := Nat.le_trans h.early lo
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le low
  have e : r+d+r'=r'+d+r := by omega
  have := h.offset (Nat.le_trans h.early pos) low align e
  exact ⟨_,e,by omega,h.arrived lo e a,by omega⟩

theorem opens (pos : q≤a.output) (e : a.Shift a' r r') (near : m≤E.radius)
    (ok : F.OpenOK m w a) : F.OpenOK m v a' := by
  have west (u : D₀.W.Raw) : F.UsesWest m a.origin u w a.output →
      F.UsesWest m a'.origin u v a'.output := by
    intro f j k
    obtain ⟨j',d,p⟩ := h.symm.earlierClaim
      (by have := h.shift;have := e.output;omega) e.output.symm near k
    rw [e.origin_shift,show a.origin+((r':Int)-r)-j=a.origin-j' by omega]
    exact f _ p

  refine ⟨h.valid,?_⟩
  have v₀ := ok.2
  have d : a'.west=a.west := by rw [PortRef.west,PortRef.west,e.kind,e.saved]
  rw [d,←e.saved]
  cases t : a.west with
  | some y => rw [t] at v₀;exact west y v₀
  | none =>
    rw [t] at v₀
    obtain ⟨l,t,⟨j,p,r₀⟩,s⟩ := v₀
    obtain ⟨j',eq,k⟩ := h.prev pos e.output p
    refine ⟨l,t,⟨j',k,?_⟩,west _ s⟩
    rw [e.origin_shift,show a.origin+((r':Int)-r)-j'=a.origin-j by omega]
    exact r₀


end Rear
end
end GSH.Mixed.Cold
