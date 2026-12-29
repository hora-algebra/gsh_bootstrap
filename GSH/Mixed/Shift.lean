module

public import GSH.Mixed.Flagged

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
def stride (K : Nat) := 3*(K+23)


theorem Phase.birth_event (h : Phase J E v S w t) (fin : F.Final) (hv : Listed V) :
    S.first=0 ∨ ∃ i, (terms J E v fin hv).paid i ∧
      Attend (F.changed v) S.first ∧ block (F.changed v) S.first=i+1 := by
  obtain ⟨r,f⟩ := h
  cases r with
  | start => exact .inl rfl
  | @paid S w t i j d a k o =>
    have u : Crossing J E v S w t i j d := ⟨⟨a,.step k o f⟩,k,o⟩
    rw [advance_first]
    have := u.positive
    exact Or.inr ⟨_,⟨_,⟨_,_,_,_,_,_,u,rfl⟩,rfl⟩,u.visit,
      by dsimp only [medal];omega⟩

theorem Located.paid_site (h : Located J E v q S w x)
    (visit : Attend (F.changed v) q) (blockAt : block (F.changed v) q=i+1)
    (l : (terms J E v fin hv).paid i) : S.first=q := by
  obtain ⟨a,⟨S₀,w₀,t₀,i₀,j₀,d,k,rfl⟩,e⟩ := l
  have y := appointment_eq visit (show block (F.changed v) q-1=i by omega)
  have z : S₀.position t₀ j₀=q := (appointment_eq k.visit e).symm.trans y
  have nxt := k.phase.next k.due k.ordinary
  have u := nxt.located (by rw [advance_first,z];exact h.live)

  rw [advance_first,z] at u
  have s := h.waiting.same fin hv u.1.waiting
  rw [s.1,advance_first,z]

theorem Located.old_birth (h : Located J E v q S w x)
    (tick : block (F.changed v) q=i+1) (old : 0<j)
    (no : ¬(terms J E v fin hv).laterPay j i) :
    block (F.changed v) S.first≤j := by
  have u : block (F.changed v) S.first≤block (F.changed v) q :=
    Line.label_mono _ h.after
  rcases h.phase.birth_event fin hv with e|⟨a,m,z,v⟩
  · rw [e]
    have k : block (F.changed v) 0≤1 := by
      apply (F.changed v).label_le.mpr
      have := (F.changed v).chart.lower ((F.changed v).pick 0) 1
      omega
    exact Nat.le_trans k (by omega)
  apply Nat.le_of_not_gt
  intro k
  exact no ⟨a,by omega,by omega,m⟩

end Dossier
end
end GSH.Mixed.Cold

