module

public import GSH.Mixed.Appointments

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



theorem Phase.born_live (h : Phase J E v S w t) (owner : S.start.owner≠none) :
    Attend (F.changed v) S.first := by
  obtain ⟨_,_,_,_,_,_,a,rfl,_⟩ := h.prev owner
  rw [advance_first]
  exact a.visit

theorem appointment_eq {P : Line} (u : Attend P i) (e : block P i-1=j) :
    Turn P j=i := by
  obtain ⟨z,k,f⟩ := u
  rw [block,P.visit f z,Nat.add_sub_cancel] at e
  subst j
  exact f

theorem Phase.located (h : Phase J E v S w t) (u : S.first<(F.changed v).bound) :
    Located J E v S.first S w [] ∧ t=rest v S.first := by
  have k : index (erase v) S.first=(erase S.past).length := by
    rw [h.text,←h.reached.canonical.index_eq t,erase_head];rfl
  have m : t=rest v S.first := by rw [rest,k,h.text,List.drop_left]
  have y : prior v S.first=erase S.past := by rw [prior,k,h.text,List.take_left]
  refine ⟨⟨?_,?_,u⟩,m⟩
  · rw [List.nil_append,←m];exact h
  rw [←m,y];exact Waiting.blank h.reached

theorem Won.issued_here (h : Won J E v r₁) (c : r₁.issued q) (g : r₁.kind=.low) :
    let a := Turn (F.changed v) q
    ∃ S w j d, Located J E v a S w [] ∧ S.first=a ∧
      S.Due J E (rest v a) 0 j d ∧ low d.plan ∧ d.plan.mode≠Pay.Mode.terminalV := by

  obtain ⟨S,w,t,i,j,d,e,rfl⟩ := h
  have y := c.2
  simp only [medal,decide_eq_true_eq] at y
  subst i
  have u := e.phase.born_live e.granted.earlier
  have k : block (F.changed v) S.first-1=q := by
    have m : 2*(block (F.changed v) S.first-1)=2*q := c.1
    omega
  have x := appointment_eq u k
  obtain ⟨l,rfl⟩ := e.phase.located u.1
  dsimp only
  rw [x]
  refine ⟨S,w,j,d,l,rfl,e.due,?_,e.ordinary⟩
  dsimp only [medal] at g
  split at g
  · assumption
  contradiction

theorem Entire.actual (h : Entire J E v) (g : q≤(visits F v live history).last)
    (h₀ : Won J E v r₁) (c : r₁.issued q) (e : r₁.kind=.low) :
    ∃ i, (visits F v live history).Witness p.L.R p.L.d i q := by
  obtain ⟨_,_,_,_,l,m,d,z,_⟩ := h₀.issued_here c e
  obtain ⟨_,_,_,o⟩ := d.1.earlier_v z
  obtain ⟨i,b,_⟩ := l.recall h g m o
  exact ⟨i,b⟩

end Dossier
end
end GSH.Mixed.Cold

