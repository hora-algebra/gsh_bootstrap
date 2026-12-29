module

public import GSH.Mixed.InUse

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

namespace Dossier

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}


variable {r₁ r₂ : Award}



namespace Located
variable {fin : F.Final} {hv : Listed V}

theorem no_terminal (h : Located J E v q S w x)
    (later : block (F.changed v) q+E.times.terminal<count (F.changed v))
    (k : S.Due J E (x++rest v q) i j d₀)
    (before : i≤x.length) : d₀.plan.mode≠Pay.Mode.terminalV := by
  intro m
  have b : block (F.changed v) (S.position (x++rest v q) (i-1)) ≤ block (F.changed v) q :=
    Line.label_mono _ (Nat.le_trans (point_order _ _ (by omega))
      (Nat.le_of_eq h.stamp))
  have := h.phase.terminal_cap k m
  omega

theorem no_ordinary (h : Located J E v q S w x)
    (visit : Attend (F.changed v) q)
    (tick : block (F.changed v) q=r+1) (late : 0<r)
    (free : (terms J E v fin hv).free r)
    (k : S.Due J E (x++rest v q) i j d₀)
    (before : i≤x.length) (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    False := by
  have a : Crossing J E v S w (x++rest v q) i j d₀ := ⟨h.phase,k,o⟩
  have endAt := (k.1.ordinary o).1
  have hi : q<S.position (x++rest v q) j :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq h.stamp.symm) (point_strict _ endAt (Nat.le_of_not_gt (h.waiting.quiet k.1)))
  have last := strict_block a.visit hi
  apply free
  refine ⟨_,⟨_,_,_,_,_,_,a,rfl⟩,?_⟩

  dsimp only [Award.held,medal]
  refine ⟨by omega,?_⟩
  by_cases e : i-1<x.length
  · have y : S.position (x++rest v q) (i-1)<q :=
      Nat.lt_of_lt_of_eq (point_strict _ h.at_gap e) h.stamp
    have := strict_block visit y
    exact .inl (by omega)
  have m : i=0 := by omega
  have p : i-1=x.length := by omega
  rw [p,h.stamp,tick]
  exact .inr ⟨by omega,decide_eq_true m⟩

theorem free (h : Located J E v q S w x)
    (visit : Attend (F.changed v) q)
    (tick : block (F.changed v) q=r+1) (late : 0<r)
    (free : (terms J E v fin hv).free r)
    (later : block (F.changed v) q+E.times.terminal<count (F.changed v)) :
    ¬Busy J E S (x++rest v q) x.length := by
  rintro ⟨i,j,d,k,l⟩
  exact h.no_ordinary visit tick late free k l (h.no_terminal later k l)

end Located

end Dossier
end
end GSH.Mixed.Cold

