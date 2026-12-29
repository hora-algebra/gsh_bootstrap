module

public import GSH.Mixed.CloseAt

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

namespace CloseAt
variable (h : CloseAt F v w r q)
include h

theorem send
    (room : m≤elapsed (F.changed v) r q) (a : F.newer v q m=some packet) :
    F.newer w q m=some packet := by
  obtain ⟨i,c,_,lim,low,seen,post,rfl⟩ := Almanac.witnessed a
  have u : r≤i := by
    apply Nat.le_of_not_gt
    intro bad
    have b := AtAge.strict bad h.arrive h.low
    rcases seen with ⟨rfl,_⟩|⟨_,_,e⟩
    · have := h.low;omega
    omega
  rw [Almanac.newer_visit h.mirror.left low ((h.stage u low).mp seen) lim,←h.same,post];rfl

theorem shared (room : m≤elapsed (F.changed v) r q) :
    Pay.Tape.cut (m+1) (F.newer v q)=Pay.Tape.cut (m+1) (F.newer w q) := by
  funext k
  simp only [Pay.Tape.cut]
  split
  · next e =>
    apply option_eq
    intro packet
    have eq := h.elapsed_eq (Nat.le_refl _) h.low
    exact ⟨h.send (by omega),h.mirror.send (by omega)⟩
  rfl

end CloseAt

end Dossier

namespace Entries
variable {q' r' : Nat}
variable (h : Entries F w v r r')
include h

theorem initial (bound : m<p.L.d) (live : Attend (F.changed w) r)
    (now : Attend (F.changed w) q) (before : r≤q)
    (eq : q+r'=q'+r) (paid : block (F.changed w) r+m=block (F.changed w) q) :
    Pay.Tape.cut (m+1) (F.newer v q')=Transport.tape ((r':Int)-r)
      (Pay.Tape.cut (m+1) (F.newer w q)) := by

  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le before
  rw [show q'=r'+n by omega]
  have size : elapsed (F.changed w) r (r+n)=m := by rw [elapsed,ite_eq_left now];omega
  have edge : AtAge (F.changed w) (r+0) (r+n) m := by
    rw [Nat.add_zero]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with e|e
    · rw [←e,Nat.add_zero] at paid ⊢
      exact .inl ⟨rfl,by omega⟩
    exact .inr ⟨by omega,live,size⟩
  funext k
  simp only [Transport.tape,Pay.Tape.cut]
  split
  · next e =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|lt
    · exact h.paid edge (Nat.zero_le _) bound
    exact h.internal (by omega)
  rfl

end Entries
end
end GSH.Mixed.Cold
