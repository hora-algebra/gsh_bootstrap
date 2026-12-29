module

public import GSH.Mixed.NoRepeat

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



theorem barrier_early {f : Nat → Bool} (k : ∀ i,m<i → i≤q → f i=false) :
    barrier f q≤m := by
  induction q with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    by_cases h : m<q+1
    · rw [barrier,k _ h (Nat.le_refl _),ite_eq_right (by decide)]
      exact ih (fun i a b => k i a (Nat.le_succ_of_le b))
    exact Nat.le_trans barrier_le (Nat.le_of_not_gt h)

theorem Origin.post (z : Origin F v ((visits F v live history).time q) age.val packet)
    (g : q≤(visits F v live history).last)
    (lo : p.L.R≤age.val) :
    ∃ i, (visits F v live history).Witness p.L.R p.L.d i q ∧
      q=i+age.val ∧ ∃ c, F.readPost (erase v) ((visits F v live history).time i)=some c ∧
        packet=Register.emit Content.target (.inl c) := by
  obtain ⟨r,c,u,_,time,k,e,no⟩ := z
  obtain ⟨i,b,rfl⟩ := (path.identifies (history:=history) (ok:=live)).mp u
  have y : i+1+age.val=q+1 := by
    rw [←path.counts b,←path.counts (history:=history) (ok:=live) (P:=F.line (erase v)) (π:=v) g]
    exact time
  let P := visits F v live history
  have h : i<q := by have := p.L.age;omega
  have mild (j : Nat) (l : i<j) (r : j≤q) : P.general j=false := by
    have y : j≤P.last := Nat.le_trans r g
    exact Bool.eq_false_iff.mpr (mt path.marked.mp
      (no (P.time j) (P.strict l y) (P.order r g)))

  have w : P.floor (q-1)≤i :=
    barrier_early (f:=P.general) (fun j l r => mild _ l (by omega))
  exact ⟨i,⟨⟨h,g,mild _ h (Nat.le_refl _),w⟩,
    (Almanac.post_valid k).2.2.1,by omega,by omega⟩,by omega,c,k,e⟩

theorem Located.initial (a : Located J E v q S w x) (r : S.first=q) : x=[] := by
  have z := a.stamp
  rw [position,cut] at z
  unfold first at r
  have k : headAt x=0 := by omega
  have e := Canonical.counted.mpr a.canonical
  rw [k,index_zero] at e
  exact List.eq_nil_of_length_eq_zero e.symm

theorem Located.recall (a : Located J E v ((visits F v live history).time q) S w x)
    (h : Entire J E v)
    (g : q≤(visits F v live history).last)
    (r : S.first=(visits F v live history).time q)
    (o : S.start.owner=some (Parent p age letter price)) :
    ∃ i, (visits F v live history).Witness p.L.R p.L.d i q ∧
      q=i+age.val ∧ ∃ c, F.readPost (erase v) ((visits F v live history).time i)=
        some (c,letter) := by
  obtain ⟨lo,z,_,_,table,_⟩ := a.phase.reached.valid_V o
  have y := h.caches a.phase.reached a.phase.text table
  rw [r] at y

  obtain ⟨i,u,l,c,d,b⟩ := y.post g lo
  have e : c=(z,letter) := Sum.inl.inj (congrArg Pay.Packet.raw b.symm)
  exact ⟨i,u,l,z,e ▸ d⟩

end Dossier
end
end GSH.Mixed.Cold

