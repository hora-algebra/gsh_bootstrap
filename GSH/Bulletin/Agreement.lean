module

public import GSH.Bulletin.Field

@[expose] public section

/-! A common displayed state can be probed on an arbitrary
continuation. Neither earlier syntax nor origin times need agree. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

variable {S S₁ : RegisterState A M V D b Aux g.d}
    {cap : AuditCap A M (Record D M V b Aux) g.d}
    {X Y : Type}
namespace Bulletin
variable {f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {w' : Journal A M (Record D M V b Aux) g.d}

variable {get : Y → Header p M V X}
    {read : ((J.press E cap phi).agenda.queries L).Reader}

theorem agree (cover : Covered J E cap)
    (decode : Accurate cap f phi get)
    (left : Dossier.Waiting J E u y S x) (lx : x≠[])
    (right : Dossier.Waiting J E t y S₁ v) (rx : v≠[])
    (same : read.C.act u=read.C.act t) :
    S.start=S₁.start ∧ S.cache=S₁.cache ∧
      f (S.script (x++y)) S.first (headAt u)=
      f (S₁.script (v++y)) S₁.first (headAt t) := by
  have a := now (read:=read) cover decode left lx
  rw [same,now cover decode right rx] at a
  obtain ⟨e,j⟩ := Prod.mk.inj (Option.some.inj a.symm)
  exact ⟨e,Prod.mk.inj j⟩

variable {Y' : Type} {bits : Y → Header p M V (X × Y')}
    {g₀ : Journal A M (Record D M V b Aux) g.d → Nat → Nat → Y'}
theorem left (acc : Accurate cap (fun w i j => (f w i j,g₀ w i j)) phi
    bits) :
    Accurate cap f phi (fun y => ((bits y).1,(bits y).2.1,(bits y).2.2.1)) := by
  intro S x y
  dsimp only
  rw [acc]

theorem right (acc : Accurate cap (fun w i j => (f w i j,g₀ w i j)) phi
    bits) :
    Accurate cap g₀ phi (fun y => ((bits y).1,(bits y).2.1,(bits y).2.2.2)) := by
  intro S x y
  dsimp only
  rw [acc]

end Bulletin

end
end GSH.Mixed.Cold

