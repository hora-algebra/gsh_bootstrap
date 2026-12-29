module

public import GSH.Mixed.AffineValue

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

variable (read : ((J.press E A phi).agenda.queries L).Reader)
    (test : ((J.press E A phi).agenda.queries L).Tests)
    (cover : Covered J E A) (laws : Laws T)
include test cover

include laws
theorem Waiting.here (h : Waiting J E t y S x) (clear : seals t=0) (z : V) :
    read.pass T (read.C.act t,z) y=
      (read.C.act (t++y),S.resume J E x y z) := by
  by_cases e : y=[]
  · subst y
    have f : S.Quiet J E x (x.length+1) := by simpa using h.quiet
    have c := h.arrived.clear
    have g : ¬Through x := by
      intro hard
      rw [←h.place,seals_append,c,hard.count] at clear
      omega
    simp [resume,free_value f,Dispatching.balance,g,levy,laws.onto.transport,T.origin,T.id,Tape.prod]
  have n := h.arrived.total read test cover laws T.zero
  rw [Inquiry.Reader.pass_append,h.run read test cover e, laws.onto.transport,
    ←List.append_assoc,h.place] at n
  have f := read.translate T (read.C.act t) y z T.zero
  rw [T.origin,n] at f
  exact f

theorem Waiting.value_at (h : Waiting J E t y S x) (clear : seals t=0) (z : V) :
    (read.pass T (read.C.act t,z) y).2=S.resume J E x y z :=
  congrArg Prod.snd (h.here read test cover laws clear z)

end Dossier
end
end GSH.Mixed.Cold

