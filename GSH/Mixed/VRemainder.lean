module

public import GSH.Mixed.VBill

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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan


theorem ticket (ok : Reserves J) :
    Payable o.plan e ∧ F.Travel (attach S.past x) t 0 h (repriced T x slot o e) := by
  suffices z : Payable o.plan e ∧ F.Travel S.past (x++t) x.length (x.length+h)
      (repriced T x slot o e) from
    ⟨z.1,(loan.passage.travel _ _ _).mp z.2⟩
  let P := F.line (erase (S.script (x++t)))
  have start : headAt S.past≤point S.past (x++t) slot := (bounds _ _ _).1
  have current : headAt S.past≤point S.past (x++t) x.length := (bounds _ _ _).1
  have valid : (repriced T x slot o e).plan.valid := reduced_valid loan.moves.2.1
  have can : FirstGap (x++t) x.length := (FirstGap.split _ _).mpr loan.cut
  rcases loan.moves.2.2.2 with now|now
  · have mode : d₀.plan.mode≠Pay.Mode.terminalV := by
      rw [loan.plan,Ne,Mandate.terminal loan.moves.2.1]
      exact now.2.2.open
    obtain ⟨lt,guard⟩ := loan.after mode
    have mv : o.plan.aim.Moves P s.δ (point S.past (x++t) slot)
        (point S.past (x++t) (x.length+h)) :=
      (current_moves (t:=x++t) start).mp now.2.2
    obtain ⟨safe,w⟩ := loan.span.ordinary (mand:=o.plan) mv lt guard
      (loan.arrived.order ok loan.drawn)
    exact ⟨safe,loan.moves.1,valid,can,.inl
      ⟨now.1,loan.finish,(current_moves (t:=x++t) current).mpr w⟩⟩
  have end₀ : o.plan.aim.Closes P (point S.past (x++t) slot) :=
    (current_close (t:=x++t) start).mp now.2.2
  obtain ⟨safe,w⟩ := loan.span.final (mand:=o.plan) end₀ loan.start.alive
  exact ⟨safe,loan.moves.1,valid,can,.inr
    ⟨now.1,now.2.1,(current_close (t:=x++t) current).mpr w⟩⟩

theorem resend_as (op : Operating J E)
    (ord : f.remaining=some (repriced T x slot o e)) :
    Resent J E S x t key h d₀ f (repriced T x slot o e) := by
  obtain ⟨safe,r⟩ := loan.ticket op.safe
  exact ⟨loan.toSaved,ord,r,by rw [loan.plan];exact safe.compatible,loan.amount op.laws⟩

theorem relative : E.beat S.past (x++t) slot+e=E.beat S.past (x++t) x.length := by
  rw [beat_read E loan.arrived.valid,beat_read E loan.arrived.valid]
  obtain ⟨n,x₁⟩ := loan.start.2
  have eq : (F.changed (S.script (x++t))).chart.step (S.position (x++t) slot) e=
      S.position (x++t) x.length :=
    (continue_on _ _ _ (bounds _ _ _).1 _).trans loan.elapsed
  exact (Line.proceed _ x₁ eq loan.finish.1).symm


end Bill

end Dossier
end
end GSH.Mixed.Cold

