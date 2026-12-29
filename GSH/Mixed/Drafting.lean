module

public import GSH.Mixed.PayState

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}


namespace Almanac
variable (F) (w) (A : AuditCap α M (Record D₀ M V b Aux) g.d)

def writer : Author (Symbol α M (Record D₀ M V b Aux) g.d) p M V
    (Content p M V) (Publication p M V A) where
  decide t i d := d.plan.notify F w A t i
  finite d := d.plan.announceable F w A
  mode := rfl
  blank := ⟨False,0,false,false,⟨⟨.generalH,.skip,fun _ => false,
    fun _ => (A.nil,Start.first p M V)⟩,0,fun _ => none⟩,T.zero⟩
  inert h := h
  missed := rfl

theorem writer_fixed : (F.writer w A).Fixed F w :=
  fun _ _ _ d h _ => d.plan.notify_stable F w A h

theorem writer_fits (e : F.Supports A) (t : Incidence.Program α M V D₀ b Aux g.d)
    (i : Nat) (v : Bid p M V) (o : Option (Pay.Owner (Content p M V)))
    (x : Incidence.Program α M V D₀ b Aux g.d) :
    permitted L (attach (A.specimen (((F.writer w A).decide t i v).command.give o).1) x)
       ↔ WellFormed L (erase w++t.take i++x) := by
  have u := e.fits (v.plan.entered F w (t.take i) (t.drop i)) x
  rw [Mandate.entered_erase] at u
  exact u

end Almanac
end
end GSH.Mixed.Cold

