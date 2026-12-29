module

public import GSH.Mixed.WindowScales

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



def Busy (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (m : Nat) :=
  ∃ i j d, S.Due J E t i j d ∧ i≤m

theorem Granted.terminal_cap (h : S.Granted J E t i j d₀)
    (e : d₀.plan.mode=Pay.Mode.terminalV) :
    E.beat S.past t t.length≤E.beat S.past t (i-1)+E.times.terminal := by
  have k := h.checks.terminalShort (by rw [h.terminal];exact decide_eq_true e)
  change ((S.sample J E t).episode E.times U).block (applyAt t.length) ≤ _ at k
  rw [Booklet.application_block,poll_start] at k
  change E.beat S.past t (t.length+1-1)≤_ at k
  rwa [Nat.add_sub_cancel] at k

theorem Due.terminal_early (h : S.Due J E t i j d₀)
    (e : d₀.plan.mode=Pay.Mode.terminalV) : S.Quiet J E t t.length := by
  rw [←(h.1.end_eq e).1]
  exact h.2


theorem Phase.terminal_end (f : Phase J E v S w t) (h : S.Due J E t i j d₀)
    (e : d₀.plan.mode=Pay.Mode.terminalV) : v=attach w t := by
  exact f.later.same (.ending h e rfl)

theorem Phase.terminal_cap (f : Phase J E v S w t) (h : S.Due J E t i j d₀)
    (e : d₀.plan.mode=Pay.Mode.terminalV) : count (F.changed v)≤
      block (F.changed v) (S.position t (i-1))+E.times.terminal := by
  have k := h.1.terminal_cap e
  rw [beat_read E h.1.valid,beat_read E h.1.valid] at k
  have y := f.terminal_end h e
  have x := f.held.count (i:=S.position t t.length) (bounds _ _ _).1
  have z := f.held.count (i:=S.position t (i-1)) (bounds _ _ _).1
  rw [←y] at x z
  have u : headAt (erase v)=S.position t t.length := by
    rw [f.text,head_advance,erase_head,position,point,gap.at_last]
  have lim : (F.changed v).bound≤S.position t t.length+1 := by
    rw [←u]
    exact F.within _ (f.word.symm ▸ h.1.valid)
  have d : block (F.changed v) (S.position t t.length)=count (F.changed v) :=
    Line.finish _ lim
  omega


end Dossier
end
end GSH.Mixed.Cold

