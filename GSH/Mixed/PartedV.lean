module

public import GSH.Mixed.PartedU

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


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem post (pos : r≤i) (e : i+r'=i'+r) :
    portPost (F.line (erase w)) i + r'=portPost (F.line (erase v)) i' + r := by
  have z := h.suffix.pick (h.map e) (by have := h.wide;omega)
  have y := h.aligned
  have t : (F.line (erase w)).bound+r'=(F.line (erase v)).bound+r := h.stop
  unfold portPost
  split <;> split <;> omega

theorem asksV (J : Dispatching F)
    (u : a.Own c L (erase w)) (y : a'.Own c' L (erase v)) (pos : r≤a.output)
    (le : a.output≤j) (e : a.Shift a' r r') (f : c.Shift c' r r')
    (d : j+r'=j'+r) :
    F.askV J.S J.reg J.step J.minV w a.output j=
      F.askV J.S J.reg J.step J.minV v a'.output j' := by
  have z := h.post (Nat.le_trans pos u.order) f.output
  have ok : F.vArrives w a.output j ↔ F.vArrives v a'.output j' := by
    rw [Almanac.v_spec u,Almanac.v_spec y]
    exact and_congr (iff_of_true h.ok h.valid) (by omega)
  have left : l<a.output := by have := h.wide;have := (F.measured _ h.ok).pos;omega
  have g := h.suffix.segment (h.map e.output) (h.map d) left (by omega)
  have d₀ := h.suffix.debit (reg:=J.reg) J.ready u.start.1 y.start.1 (h.moved e)
    (by have := h.far pos;omega)
  rw [Almanac.askV,Almanac.askV,d₀,g,ok]

theorem low (J : Dispatching F) (size : b≤L) (pos : r≤i) (le : i≤j)
    (e : i+r'=i'+r) (d : j+r'=j'+r) {o : Ticket p M V}
    (claim : J.low w i j=some o) : J.low v i' j'=some o := by
  obtain ⟨a,c,u,rfl⟩ := Dispatching.low_valid claim
  obtain ⟨a',c',y,x,f⟩ := h.own u (Nat.le_trans pos u.order)
  obtain rfl : i'=a'.output := by have := x.output;omega
  rw [J.low_own u,h.asksU J size u.start.1 y.start.1 pos le x d,
    h.asksV J u y pos le x f d,f.kind,f.saved] at claim
  rwa [J.low_own y]

theorem calls (ok : Equipped J E) (pos : r≤i) (le : i≤j)
    (e : i+r'=i'+r) (d : j+r'=j'+r) :
    J.all w i j=J.all v i' j' := by
  by_cases b : Attend (F.changed w) i
  · rw [J.high_visit h.ok b,J.high_visit h.valid ((h.attend pos e).mp b)]
    exact h.high ok pos (Nat.le_trans pos le) e d
  rw [Dispatching.all,Dispatching.all,ite_eq_right (fun a => b a.2),
    ite_eq_right (fun a => b ((h.attend pos e).mpr a.2))]
  apply option_eq
  intro o
  exact ⟨h.low J ok.size pos le e d,
    h.symm.low J ok.size (by omega) (by omega) e.symm d.symm⟩


end Parted
end
end GSH.Mixed.Cold
