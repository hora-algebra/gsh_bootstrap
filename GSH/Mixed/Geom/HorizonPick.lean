module

public import GSH.Mixed.Geom.HorizonOffset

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



namespace Horizon

theorem post_pick (wf : WellFormed L t) (known : a.Known L t)
    (live : i<(F.line t).bound) (low : a.output<i) (high : i≤a.output+2*s.δ)
    (mark : (F.line t).post i) : (F.line t).pick a.output=i := by
  let A := F.actual t wf
  obtain ⟨u,f,v,inst,_,e,_⟩ := Spot.installed (A:=A) known
  obtain ⟨b,hb,pos⟩ := (A.post i).mp mark
  have c : Tape.compulsory T R s t b := hb
  obtain ⟨x,k,j,y,r,out,right,_,center⟩ := c.exact wf F.space
  have nonempty := (Kind.sides _).mpr (Or.inr right)
  have := j.isLt
  have := F.space.facts
  have := F.space.large
  have := F.space.long
  have place : Geom.post s u f v=i := by
    rcases inst.output.trichotomy out wf inst.active nonempty with
      left|⟨same,_,eq,_,suffix⟩|right
    · unfold GSH.Sites.place locate at *
      omega
    · subst j r
      unfold Geom.post GSH.Sites.place atCenter locate at *
      omega
    · unfold GSH.Sites.place locate at *
      omega
  rw [←place,←e]
  have := inst.slot_before
  exact inst.first (by omega) (by omega) (by change _<A.stop at live;omega)

end Horizon
end
end GSH.Mixed.Cold
