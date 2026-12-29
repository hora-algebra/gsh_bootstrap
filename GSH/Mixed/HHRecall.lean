module

public import GSH.Mixed.HHExpect
public import GSH.Mixed.HHAged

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

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index₀ : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace Hearing
variable (call : Hearing J E w u x₀ role i c₀ k h₀ o)
include call


theorem remember (now : Frontier E w q) (ready : Pending w x₀)
    (lt : i<q ∨ i=q ∧ role=.old) (after : q<h₀)
    (dur : block (F.changed w) q≤block (F.changed w) i+capacity p)
    (life : (Notice.sender E w u role i).life≤capacity p) :
    ∃ e₀, role=e₀.role ∧ StoredClaim J E w q x₀ u e₀ i c₀ k o := by
  obtain ⟨time,before⟩ := call.earlier now ready lt
  obtain ⟨term,stored⟩ := call.issue.record
  have x : block (F.changed w) i≤block (F.changed w) c₀ :=
    (F.changed w).label_mono call.span
  have y : block (F.changed w) i≤block (F.changed w) k :=
    (F.changed w).label_mono call.early
  have u₁ : block (F.changed w) c₀≤block (F.changed w) q :=
    (F.changed w).label_mono (by rcases time with a|a <;> omega)
  have v₁ : block (F.changed w) k≤block (F.changed w) q := (F.changed w).label_mono before
  let start : Tick p := ⟨block (F.changed w) q-block (F.changed w) i,by omega⟩
  let finish : Tick p := ⟨block (F.changed w) q-block (F.changed w) c₀,by omega⟩
  let age : Tick p := ⟨block (F.changed w) q-block (F.changed w) k,by omega⟩
  let m := Notice.sender E w u role i
  let ttl : Tick p := ⟨m.life,by unfold m;omega⟩
  let e : EarlierOrder p M V := ⟨role,age,finish,start,ttl,(Archive.localField q m.row).row,
    term,fun z => o.price (T.mul (prod T (between (erase w) k q)) z)⟩
  have win : Queue.window F w q i m e :=
    ⟨call.source,by simp only [e,start];omega,rfl,rfl⟩
  have close : block (F.changed w) c₀+e.finish.val=block (F.changed w) q := by
    simp only [e,finish]
    omega
  exact ⟨e,rfl,call.past,call.early,call.issue,call.span,time,before,win,close,
    ⟨call.seat,by simp only [e,age];omega,stored,rfl⟩,call.passed,call.clear,
    Queue.memory now.here (Nat.le_of_lt after) win close call.prediction⟩

end Hearing
end
end GSH.Mixed.Cold
