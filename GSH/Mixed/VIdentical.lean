module

public import GSH.Mixed.VSame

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


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan

theorem common_elapsed
    (common : CommonSite F S.first (S.script (x++t)) (S.script (x++t')) N)
    (low : S.position (x++t) x.length≤N) :
    (F.line (erase (S.script (x++t')))).chart.step (S.position (x++t') slot) e=
      S.position (x++t') x.length := by
  have early : S.position (x++t) slot≤S.position (x++t) x.length := point_order _ _ loan.earlier
  have a := (common.same_visit (Nat.le_trans early low)).mp loan.start
  have b := (common.same_visit low).mp loan.finish
  have eq := loan.relative
  rw [beat_read E loan.arrived.valid,beat_read E loan.arrived.valid,common.same_block low,
    common.same_block (Nat.le_trans early low)] at eq
  obtain ⟨_,n,z⟩ := Orbit.suffix a b early
  have count : block (F.changed (S.script (x++t'))) (S.position (x++t) slot)+n=
      block (F.changed (S.script (x++t'))) (S.position (x++t) x.length) :=
    (Line.proceed _ (Classical.choose_spec a.2) z b.1).symm
  have same : n=e := by omega
  subst n
  simp only [position,point_common S.past loan.earlier t' t,
    point_common S.past (Nat.le_refl x.length) t' t]
  exact ((common.following.after _).orbit (show S.first≤S.position (x++t) slot from
    (bounds ..).1) _).symm.trans z

theorem common_beat
    (common : CommonSite F S.first (S.script (x++t)) (S.script (x++t')) N)
    (low : S.position (x++t) x.length≤N) :
    retired E S x t' key := by
  rcases loan.old with clear|age
  · exact .inl clear
  have before : key-1≤x.length := by have := loan.before;omega
  have start : S.position (x++t) (key-1)≤N := Nat.le_trans (point_order _ _ before) low
  rw [beat_read E loan.arrived.valid,beat_read E loan.arrived.valid,common.same_block low,
    common.same_block start,position,position,point_common S.past before t t',point_common S.past (Nat.le_refl _) t t'] at age
  right
  rw [beat_read E common.second,beat_read E common.second]
  exact age


end Bill

end Dossier
end
end GSH.Mixed.Cold

