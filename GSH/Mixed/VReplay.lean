module

public import GSH.Mixed.VLent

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

variable {place : Position p} {r₁ : Nat}

theorem copy_tape
    (c : Cold.Crossing F S.past x t t')
    (cut : Canonical x)
    (draw : (J.pages E S.past S.start).draw (x++t) key slot=some o)
    (move : F.Travel S.past (x++t) slot x.length o)
    (ord : o.plan.mode≠Pay.Mode.terminalV)
    (ready : Cold.Due F S.past (x++t) (E.times.near+E.times.delay) key x.length) :
    (J.pages E S.past S.start).draw (x++t') key slot=some o ∧
      F.Travel S.past (x++t') slot x.length o := by
  have k : (J.pages E S.past S.start).Causal F S.past (E.times.near+E.times.delay) :=
    Screening.causal _ (Source.causal ..)
  exact ⟨k c cut ready draw (move.ord ord),move.transfer c (move.ord ord)⟩

theorem copy_charge
    (common : CommonSite F S.first (S.script t) (S.script t') N)
    (draw : (J.pages E S.past S.start).draw t key slot=some o)
    (move : F.Travel S.past t slot h o)
    (ord : o.plan.mode≠Pay.Mode.terminalV)
    (ready : Cold.Due F S.past t (E.times.near+E.times.delay) key h)
    (before : S.position t h≤N) :
    (J.pages E S.past S.start).draw t' key slot=some o ∧
      F.Travel S.past t' slot h o ∧
      Almanac.payoff (T:=T) t slot h o=Almanac.payoff (T:=T) t' slot h o := by
  have u := move.ord ord
  have deep : S.first<S.position t h := Nat.lt_of_le_of_lt (bounds _ _ _).1 u.2.2.1
  obtain ⟨take,_⟩ := local_cut common.same u.1 deep before
  have cut : Cold.Crossing F S.past (t.take h) (t.drop h) (t'.drop h) := by
    rw [Cold.Crossing,List.take_append_drop,take,List.take_append_drop,←take]
    exact ⟨common.first,common.second,common.same.shorter before,
      fun _ a => common.tags _ (Nat.le_trans a before),u.2.2.site,
      Nat.lt_of_le_of_lt before common.later,common.pending,common.following⟩
  have len : (t.take h).length=h := by rw [List.length_take,Nat.min_eq_left u.1.1]
  have eq := copy_tape cut (J:=J) (E:=E) (key:=key) (slot:=slot) u.1.2
    (by rw [List.take_append_drop];exact draw) (by rw [List.take_append_drop,len];exact move)
      ord (by rw [List.take_append_drop,len];exact ready)
  rw [len,take,List.take_append_drop] at eq
  exact ⟨eq.1,eq.2,by rw [Almanac.payoff,Almanac.payoff,Ordered,Ordered,take]⟩


end Dossier
end
end GSH.Mixed.Cold

