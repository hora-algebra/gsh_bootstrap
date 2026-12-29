module

public import GSH.Mixed.VSurviving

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

theorem Prepared.changed
    (h₀ : Prepared J E S x t a₀ q name row f key h d₀ slot o e)
    (fin : F.Final) (hv : Listed V) (changed : Arrived J E S (x++t'))
    (common : CommonSite F S.first (S.script (x++t)) (S.script (x++t')) N)
    (early : S.first≤N) (before : q≤N)
    (room : E.beat S.past (x++t) x.length+backup E<block (F.changed (S.script (x++t))) N) :
    Prepared J E S x t' a₀ q name row f key h d₀ slot o e := by
  obtain ⟨ord,limit⟩ := h₀.alive_before common room
  have le := Nat.le_of_lt limit
  obtain ⟨pos,replay⟩ := h₀.replay fin hv changed common ord le
  refine ⟨replay,h₀.roweq.trans (h₀.transfer_row common ord le),h₀.target,
    h₀.offer.same common early before,?_⟩
  intro no
  obtain ⟨r,m,after,hold,route⟩ := h₀.funds no
  exact ⟨r,m,after,⟨pos ▸ hold.path.same common early le,hold.ready.same common early,
    hold.lower,hold.upper,hold.cover⟩,route.same common early before⟩

theorem Prepared.renew
    (h₀ : Prepared J E S x (rest v q) a₀ q name row f key h d₀ slot o e)
    (fin : F.Final) (hv : Listed V)
    (loc : Located J E v q S w x) (loc' : Located J E v' q S w' x)
    (common : CommonSite F S.first (S.script (x++rest v q)) (S.script (x++rest v' q)) N)
    (prior : q<N)
    (long : (F.line (erase v)).clock s.δ q+100*((backup E+1)*s.δ)<
      (F.line (erase v)).clock s.δ N) :
    Prepared J E S x (rest v' q) a₀ q name row f key h d₀ slot o e := by
  have low := Nat.le_of_lt prior
  have seen := h₀.finish
  rw [loc.stamp] at seen
  rw [loc.phase.word] at long
  apply h₀.changed fin hv loc'.phase.reached common (Nat.le_trans loc.after low) low
  rw [beat_read E common.first]
  have z := common.pending.further common.first loc.after seen common.here.1 long
  rw [loc.stamp]
  exact z


end Dossier
end
end GSH.Mixed.Cold

