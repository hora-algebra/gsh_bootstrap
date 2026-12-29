module

public import GSH.Mixed.Toward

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

/-- Starting at an earlier real post can require a shorter margin than
starting with the complete apparatus. Payment tags do not run across
the open segment of an ordinary receipt. -/
structure Brink (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (l l' r r' : Nat) : Prop where
  suffix : Late F (erase w) (erase v) l l'
  aligned : r+l'=r'+l
  wide : l+2*s.δ≤r
  read : ∀ i, F.readPost (erase v) (r'+i)=
    (F.readPost (erase w) (r+i)).map (Transport.post ((r':Int)-r))
  base : Attend (F.changed w) r
  other : Attend (F.changed v) r'
  agree : ∀ i, 0<i → (Paid w (r+i) ↔ Paid v (r'+i))

theorem Parted.brink (h : Parted F w v l l' r r') : Brink F w v l l' r r' :=
  ⟨h.suffix,h.aligned,by have := h.wide;omega,h.entries.post,h.prior,h.other,h.payments⟩


namespace Brink
variable (h : Brink F w v l l' r r')
include h

theorem paths : Routes (F.changed w) (F.changed v) r r' :=
  (h.suffix.road h.aligned h.wide (Nat.le_of_lt h.base.1)).routes h.base h.other h.agree

theorem entries : Entries F w v r r' :=
  ⟨h.suffix.old,h.suffix.new,h.paths.attend,h.paths.elapsedAt,h.read⟩

theorem parted (now : Attend (F.changed w) q) (pos : r≤q) (eq : q+r'=q'+r)
    (deep : (F.line (erase w)).clock s.δ r+1002*s.δ≤(F.line (erase w)).clock s.δ q) :
    Parted F w v l l' q q' := by
  have x : q+l'=q'+l := by have := h.aligned;omega
  have y := h.wide
  have est := h.suffix.discrepancy x (by omega)
  have bound := (F.line (erase w)).ordered s.δ (show l≤r by omega)
  refine ⟨h.suffix,x,by omega,by omega,now,h.paths.move pos eq now,?_⟩
  intro i a
  have p := h.agree (q-r+i) (by omega)
  rwa [show r+(q-r+i)=q+i by omega,show r'+(q-r+i)=q'+i by omega] at p

theorem time (eq : q+r'=q'+r) (low : r≤q) :
    block (F.changed w) q + block (F.changed v) r'=
      block (F.changed v) q' + block (F.changed w) r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [show q'=r'+k by omega]
  exact h.paths.count k

end Brink
end
end GSH.Mixed.Cold
