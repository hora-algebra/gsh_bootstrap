module

public import GSH.Mixed.Arrival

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


theorem Arrived.opens (e : Arrived J E S t) (cover : Covered J E A) :
    (J.press E A phi).agenda.round.Opens (erase S.past) t (S.written A) := by
  induction e with
  | start => exact Round.begins ..
  | @paid S t i j d k h o ih =>
    rw [advance_erase,←restart_outcome o (A:=A)]
    let G := (J.press E A phi).agenda
    have q := h.1.positive
    let x := t.take j
    let y := t.drop j
    have f : x++y=t := List.take_append_drop j t
    have eq : x.length=j := (List.length_take).trans (Nat.min_eq_left q.2)
    have r : S.Quiet J E (x++y) x.length := by rw [eq,f];exact h.2
    have a : G.round.Opens (erase S.past) (x++y) (S.written A) := by rw [f];exact ih
    have m : G.focus (S.written A) (x++y) x.length=
        some (i,S.outcome A F t j d.plan) := by
      rw [eq,f]
      exact (marked cover k.one).mpr ⟨_,h.1,rfl⟩
    have l := r.judged cover (by rw [f];exact k.one) a
      (List.ne_nil_of_length_pos (by omega))
    have term : ((G.poll (S.written A).1 (x++y)).request i).order.command.mode≠Pay.Mode.terminalV :=
      by rw [f,(h.1.sent (phi:=phi) cover).2];exact o
    unfold G at term m
    exact l.2 _ (by simp only [Agenda.round,m,Agenda.output,Agenda.remedy,ite_eq_right term])

/-- The unspent part x of an arbitrary clear prefix t, in
front of a particular continuation y. Every event through the
prefix has been taken into account. -/
structure Waiting (J : Dispatching F) (E : Ledger F)
    (t y : Incidence.Program α M V D₀ b Aux g.d)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  place : erase S.past++x=t
  arrived : Arrived J E S (x++y)
  quiet : S.Quiet J E (x++y) (x.length+1)

theorem Waiting.scan (h : Waiting J E t y S x) (cover : Covered J E A) :
    let e := (J.press E A phi).agenda.round.scan t y
    e.entry=S.written A ∧ e.used=x := by
  rw [←h.place]
  exact (h.quiet.stable cover h.arrived.one).all (h.arrived.opens cover)

theorem Waiting.segment (h : Waiting J E t y S x) : Segment L (t++y) := by
  rw [←h.place,List.append_assoc]
  exact h.arrived.segment

theorem Waiting.blank (e : Arrived J E S t) :
    Waiting J E (erase S.past) t S [] :=
  ⟨List.append_nil _,e,Quiet.initial⟩

theorem Quiet.next_or_paid (h : S.Quiet J E t j) :
    S.Quiet J E t (j+1) ∨ ∃ i d, S.Due J E t i j d := by

  by_cases bad : ∃ i d, S.Due J E t i j d
  · exact Or.inr bad
  left
  intro i l d k lo
  by_cases e : l=j
  · subst l;exact bad ⟨i,d,k,h⟩
  exact h k (by omega)

theorem waiting (seg : Segment L (t++y)) (clear : seals t=0) :
    ∃ S x, Waiting J E t y S x := by
  induction t using Round.snoc generalizing y with
  | nil => exact ⟨_,_,Waiting.blank (.start seg)⟩
  | append_singleton t a ih =>
    have no := clear
    rw [seals_append] at no
    rw [List.append_assoc] at seg
    obtain ⟨S,x,e⟩ := ih (by exact seg) (by omega)
    have well : Arrived J E S ((x++[a])++y) := by
      rw [List.append_assoc];exact e.arrived
    have k : S.Quiet J E ((x++[a])++y) (x++[a]).length := by
      rw [List.append_assoc,List.length_append];exact e.quiet
    have loc : erase S.past++(x++[a])=t++[a] := by rw [←List.append_assoc,e.place]
    rcases k.next_or_paid with u|⟨i,d,m⟩
    · exact ⟨S,_,loc,well,u⟩

    have nxt := well.paid_split m
    have o : d.plan.mode≠Pay.Mode.terminalV := by
      intro f
      obtain ⟨z,u⟩ := m.1.end_eq f
      rw [List.length_append (as:=x++[a])] at z
      have yy : y=[] := List.eq_nil_of_length_eq_zero (by omega)
      have g := u.count
      rw [yy,List.append_nil] at g
      rw [←loc,seals_append,g] at clear
      omega
    have b := Waiting.blank (nxt o)
    rw [advance_erase,List.take_left,loc] at b
    exact ⟨_,_,b⟩


end Dossier
end
end GSH.Mixed.Cold

