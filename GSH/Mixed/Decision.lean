module

public import GSH.Mixed.ReadyVisit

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}


variable {r₁ r₂ : Award}


variable {fin : F.Final} {hv : Listed V}
  {s₀ : GSH.Control.Scales} {Θ η : Nat}
open GSH.Dispatch GSH.Opportunity



def DataAt (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (live : 0<count (F.changed v)) (history : Nat → Nat → Option Nat)
    (q : Nat) : Option Nat → Prop
  | none => ∀ S w x, Located J E v ((visits F v live history).time q) S w x →
      ¬Busy J E S (x++rest v ((visits F v live history).time q)) x.length
  | some r =>
    let a := (visits F v live history).time q
    ∃ S w j d age letter price c,
       Located J E v a S w [] ∧ S.first=a ∧
       S.Due J E (rest v a) 0 j d ∧ low d.plan ∧ d.plan.mode≠Pay.Mode.terminalV ∧
       S.start.owner=some (Parent p age letter price) ∧
       q=r+age.val ∧ F.readPost (erase v) ((visits F v live history).time r)=some (c,letter)

theorem Entire.receiving (e : Entire J E v)
    (h : (terms J E v fin hv).ready q) (later : q+1+E.times.terminal<count (F.changed v))
    (old : 0<q) (live : 0<count (F.changed v)) (history : Nat → Nat → Option Nat) :
    ∃ post, claimed p (visits F v live history) (terms J E v fin hv) q post ∧
      DataAt J E v live history q post := by
  have g : q≤(visits F v live history).last := path.inside.mpr (show q<count (F.changed v) by omega)
  have ti : block (F.changed v) ((visits F v live history).time q)=q+1 :=
    turn_block (by omega)

  rcases h with f|⟨a,y,k,b⟩
  · refine ⟨none,f,?_⟩
    intro S w x h
    exact h.free (path.visits g) ti old f (by omega)
  obtain ⟨S,w,j,d,l,m,z,v₀,o⟩ := Won.issued_here y k b
  obtain ⟨age,letter,price,ass⟩ := z.1.earlier_v v₀
  obtain ⟨r,u,a₀,c,cfg⟩ := l.recall e g m ass
  exact ⟨some r,⟨.intro _ ⟨y,k,b⟩,u⟩,S,w,j,d,age,letter,price,c,l,m,z,v₀,o,ass,a₀,cfg⟩

end Dossier
end
end GSH.Mixed.Cold

