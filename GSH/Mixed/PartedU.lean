module

public import GSH.Mixed.PartedHigh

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


theorem counts (pos : r≤i) (e : i+r'=i'+r) (d : j+r'=j'+r)
    (a₀ : F.Counts w i j) : F.Counts v i' j' := by
  obtain ⟨_,x,y,z⟩ := a₀
  refine ⟨h.valid,(h.attend (Nat.le_trans pos y) d).mp x,by omega,?_⟩
  rintro ⟨k,t,u,g⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show r'≤k by omega)
  exact z ⟨r+m,by omega,by omega,(h.routes.attend _).mpr g⟩

theorem timely (J : Dispatching F) (size : b≤L)
    (u : a.Known L (erase w)) (y : a'.Known L (erase v)) (pos : r≤a.output)
    (e : a.Shift a' r r') (d : j+r'=j'+r)
    (good : F.uTimely J.S w a.output j) : F.uTimely J.S v a'.output j' := by
  have le := Nat.le_of_lt (Nat.lt_of_lt_of_le good.bounds.1 good.bounds.2)
  have left : l<a.output := by have := h.wide;have := (F.measured _ h.ok).pos;omega
  have k := h.suffix.uFirst J.S size u y (h.moved e) left
  have f : F.uFirst J.S (erase w) a.output+r'=F.uFirst J.S (erase v) a'.output+r := by
    have := h.aligned
    omega
  have r₀ := h.suffix.uReady J.S size u y (h.moved e) left
  have z := h.suffix.cost (h.map e.output) (h.map d) (by have := h.wide;omega) le

  have := h.offset pos (Nat.le_trans pos le) e.output d
  exact ⟨⟨r₀.mp good.1.1,h.counts (Nat.le_trans pos (Nat.le_of_lt good.bounds.1))
    f d good.1.2⟩,by have := good.2.1;omega,by have := good.2.2;omega⟩

theorem asksU (J : Dispatching F) (size : b≤L)
    (u : a.Known L (erase w)) (y : a'.Known L (erase v)) (pos : r≤a.output)
    (le : a.output≤j) (e : a.Shift a' r r') (d : j+r'=j'+r) :
    F.askU J.S J.reg J.step w a.output j=F.askU J.S J.reg J.step v a'.output j' := by
  have left : l<a.output := by have := h.wide;have := (F.measured _ h.ok).pos;omega
  have ok : F.uTimely J.S w a.output j ↔ F.uTimely J.S v a'.output j' :=
    ⟨h.timely J size u y pos e d,
      h.symm.timely J size y u (by have := e.output;omega) e.symm d.symm⟩
  have g := h.suffix.segment (h.map e.output) (h.map d) left (by omega)
  have d₀ := h.suffix.debit (reg:=J.reg) J.ready u y (h.moved e)
    (by have := h.far pos;omega)
  simp only [Almanac.askU,ok,d₀,g,h.suffix.uData J.S size u y (h.moved e) left,
    h.suffix.uRank J.S size u y (h.moved e) left (h.map d)]


end Parted
end
end GSH.Mixed.Cold
