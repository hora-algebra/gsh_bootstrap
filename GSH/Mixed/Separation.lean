module

public import GSH.Mixed.Records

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

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


variable {v₀ y' : Incidence.Program α M V D₀ b Aux g.d}

theorem Waiting.same (fin : F.Final) (hv : Listed V) (h : Waiting J E t y S x)
    (k : Waiting J E t y' S₁ v₀) : S=S₁ ∧ x=v₀ := by
  obtain ⟨c,r⟩ := Observable.exact_word S.past
  obtain ⟨A,l,enough⟩ := Covered.exists J E hv c
  let ask : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → Unit := fun _ _ _ => ()
  have views : ∀ j, Bilateral (ask j) := fun _ => Bilateral.left (Observable.fixed ())
  let z := Agenda.paired (Edition.synchronized (J.certified E A ask l.fits fin views))
  have q := z.compare h.segment k.segment
  obtain ⟨d₁,d₂⟩ := h.scan (phi:=ask) l
  obtain ⟨a₁,a₂⟩ := k.scan (phi:=ask) l
  have qa := q.2.1
  simp only [z, Agenda.paired, Agenda.matched] at qa
  have eq := d₁.symm.trans (qa.1.trans a₁)
  have req := d₂.symm.trans (q.1.trans a₂)
  obtain ⟨e,m⟩ := Prod.mk.inj eq
  obtain ⟨e,u⟩ := Prod.mk.inj e
  have n := (enough e).answer r []
  simp only [List.append_nil] at n
  have p₀ : S₁.past=S.past := Eq.mp n trivial
  exact ⟨by cases S;cases S₁;congr 1;exact p₀.symm,req⟩

end Dossier
end
end GSH.Mixed.Cold

