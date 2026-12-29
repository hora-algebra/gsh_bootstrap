module

public import GSH.Mixed.PartedAim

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


theorem PortRef.Shift.cache (e : a.Shift a' r r') :
    Transport.post ((r':Int)-r) a.cache=a'.cache := by
  have t : EqAt U ((r':Int)-r) a.right a'.right := by
    rw [e.right];exact EqAt.move .. 
  refine Prod.ext (Transport.shift_pos t) ?_
  change a.saved.right.packet=_
  rw [e.saved]
  rfl


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem copy {d : Cached p M V} (e : F.readPost (erase w) (r+i)=some d) :
    F.readPost (erase v) (r'+i)=some (Transport.post ((r':Int)-r) d) := by
  obtain ⟨_,live,_,a,k,u,_,eq,rfl⟩ := Almanac.post_valid e
  have pick : (F.line (erase w)).pick a.output<(F.line (erase w)).bound := eq.symm ▸ live
  have pos : l+2*s.δ≤a.output := by
    have := h.wide
    have := (k.post h.ok pick).2.1
    omega
  obtain ⟨c,g,s₀⟩ := h.suffix.known k
    (by have := (F.measured _ h.ok).pos;omega)
  have e := h.suffix.pick s₀.output pos
  have p : (F.line (erase v)).pick c.output=r'+i := by
    have := h.aligned;omega
  have w₀ : c.Writes := by unfold PortRef.Writes;rw [←s₀.kind];exact u
  have reg : (F.line (erase v)).pick c.output<(F.line (erase v)).bound := by
    have t : (F.line (erase w)).bound+r'=(F.line (erase v)).bound+r := h.stop
    omega

  have δ : (r':Int)-r=(l':Int)-l := by have := h.aligned;omega
  rw [←p,δ,s₀.cache]
  exact Almanac.post_exact h.valid g w₀ reg

theorem entries : Entries F w v r r' := by
  refine ⟨h.ok,h.valid,h.routes.attend,h.routes.elapsedAt,?_⟩
  intro i
  cases e : F.readPost (erase w) (r+i) with
  | some d => exact h.copy e
  | none =>
    cases k : F.readPost (erase v) (r'+i) with
    | some d => have := h.symm.copy k;rw [e] at this;contradiction
    | none => rfl


end Parted
end
end GSH.Mixed.Cold
