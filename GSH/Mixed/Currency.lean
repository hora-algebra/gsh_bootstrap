module

public import GSH.Mixed.ReceiptShift
public import GSH.Mixed.Sounding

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

def shift (S S₁ : RegisterState α M V D₀ b Aux g.d) := (S₁.first:Int)-S.first

theorem exchange (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :
    EqAt U (S.shift S₁) (S.place t j) (S₁.place t j) := by
  unfold EqAt place position point shift first
  rw [Int.emod_emod]
  conv => rhs;rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod]
  congr 1
  omega

structure Currency (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  time : ∀ j, S₁.span F t j=S.span F t j
  funds : ∀ j, S₁.uncut F t j=Transport.tape (S.shift S₁) (S.uncut F t j)

namespace Currency
variable (h : Currency F S S₁ t)
include h

theorem money (j : Nat) (d : Mandate p M V) :
    S₁.aperture F t j d=Transport.tape (S.shift S₁) (S.aperture F t j d) := by
  rw [aperture,aperture,h.funds,Transport.cut]

theorem admitted (j : Nat) (d : Mandate p M V) :
    S₁.admitted F t j d ↔ S.admitted F t j d := by
  rw [Dossier.admitted,Dossier.admitted,h.money,h.time,Transport.mode]

theorem install (j : Nat) (d : Mandate p M V) :
    S₁.install F t j d=(S.install F t j d).map (Transport.child (S.shift S₁)) := by
  rw [Dossier.install,Dossier.install,h.money,Transport.install (exchange S S₁ t j)]

theorem renewed (j : Nat) (d : Mandate p M V) :
    (S.advance F t j d).start=(S₁.advance F t j d).start := by
  dsimp only [advance]
  rw [h.install,Transport.next (exchange S S₁ t j)]

theorem table (j : Nat) (d : Mandate p M V) :
    (S₁.advance F t j d).table=Transport.tape (S.shift S₁) (S.advance F t j d).table := by
  dsimp only [Dossier.table,advance]
  rw [h.install,h.money,Transport.carry,Transport.reenter]

theorem grants (u : Sounding J E S S₁ t) :
    S.Granted J E t i j d₀ ↔ S₁.Granted J E t i j d₀ := by
  rw [prospect,prospect,u.prospect,h.admitted]

end Currency

end Dossier
end
end GSH.Mixed.Cold

