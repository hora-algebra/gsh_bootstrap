module

public import GSH.Mixed.OrdinaryFree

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



def Flagged (E : Ledger F) (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (m : Nat) (sign : Fin 3) :=
  let P := F.changed (S.script t)
  ∃ a c : PortRef α M V D₀ b Aux g.d,
    a.Own c L (erase (S.script t)) ∧ S.first≤a.output ∧
      E.pilot.Qualified E.radius (S.script t) a.output ∧
      block P a.output<m ∧ m≤block P c.output+E.times.near ∧
      (a.item c).goal.sign=sign

def Clear (E : Ledger F) (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (m : Nat) :=
  ∀ sign, ¬Flagged E S t m sign

theorem Flagged.split {sign : Fin 3} (l : Flagged E S t i sign)
    (r : Flagged E S t j sign) (ok : Almanac.permitted L (S.script t))
    (lo : i+E.times.near+23≤j) (hi : j≤i+3*(E.times.near+23))
    (wide : 4*(E.times.near+23)≤E.radius) : False := by
  obtain ⟨a,c,h₀,e₀,u,x,y,m⟩ := l
  obtain ⟨a',c',h₁,e₁,u',x',y',m'⟩ := r
  have prior : Cold.Pending (S.script t) S.first := Cold.Pending.clear _ _
  have z := h₁.span F ok prior e₁

  have l₁ : a.output<a'.output :=
    CommonSite.is_after (w:=S.script t) (F:=F) (by omega)
  have right : c.output<a'.output := h₀.apart F.opening_size h₁.start l₁
  have near : block (F.changed (S.script t)) a'.output ≤
      block (F.changed (S.script t)) c.output+E.radius := by omega
  have f := ((E.pilot.actual E.radius ok h₀).mp u).2.2.1 a' h₁.start.1 right near
  have b := ((E.pilot.actual E.radius ok h₁).mp u').2.1 c h₀.end_known right near
  exact U.opposition (m.trans m'.symm)
    (by rw [(h₁.partners F.length_pos).2];exact f)
    (by rw [(h₀.partners F.length_pos).1];exact b)

theorem four {a b c d : Fin 3} :
    a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by omega

theorem clear_window (E : Ledger F) (ok : Almanac.permitted L (S.script t))
    (wide : 4*(E.times.near+23)≤E.radius) (x : Nat) :
    ∃ i, x≤i ∧ i≤x+3*(E.times.near+23) ∧ Clear E S t i := by
  let k := E.times.near+23
  apply Classical.byContradiction
  intro no
  have f : ∀ m, m≤3 → ∃ sign, Flagged E S t (x+m*k) sign := by
    intro m z
    apply Classical.byContradiction
    intro none
    have := Nat.mul_le_mul_right k z
    exact no ⟨_,Nat.le_add_right _ _,Nat.add_le_add_left this _,fun s m => none ⟨s,m⟩⟩

  obtain ⟨a,h⟩ := f 0 (by decide)
  obtain ⟨b,w⟩ := f 1 (by decide)
  obtain ⟨c,u⟩ := f 2 (by decide)
  obtain ⟨d,v⟩ := f 3 (by decide)
  unfold k at *
  rcases four (a:=a) (b:=b) (c:=c) (d:=d) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.split w ok (by omega) (by omega) wide
  · exact h.split u ok (by omega) (by omega) wide
  · exact h.split v ok (by omega) (by omega) wide
  · exact w.split u ok (by omega) (by omega) wide
  · exact w.split v ok (by omega) (by omega) wide
  · exact u.split v ok (by omega) (by omega) wide

end Dossier
end
end GSH.Mixed.Cold

