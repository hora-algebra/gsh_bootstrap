module

public import GSH.Mixed.SampledGrid
public import GSH.Mixed.Geom.FiniteSchedule

@[expose] public section

/-!
Regular timeline calculations on the actual syntax. There
is no bound on the distance to the right origin or to the
first or second surviving signal.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape GSH.Recall Avoider
open scoped Classical
noncomputable section
variable {α M D V : Type} {L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

structure Almanac (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale)
    (C : Code α M) (L : Nat) (D : Type) where
  space : Wide s g.d L
  ha : Listed α
  hm : Listed M
  hd : Listed D
  P : Tiling s
  o : Tape α M D g.d → Int
  residue : Observable (fun t => o t % P.program.S)
  stop : Tape α M D g.d → Nat
  within : ∀ t, Tape.WellFormed L t → stop t≤headAt t+1
  limit : Probe (fun t i => i<stop t)

namespace Almanac
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
variable (F : Almanac T R s C L D)

def ruler (t : Tape α M D g.d) :=
  F.P.ruler (F.o t) (ticks s C (Tape.observed T R t) (headAt t))

def chart (t : Tape α M D g.d) := Tape.timeline T R s C t (F.stop t) (F.ruler t)

def line (t : Tape α M D g.d) := (F.chart t).line

def actual (t : Tape α M D g.d) (h : Tape.WellFormed L t) :
    Timeline T R s C L D :=
  Timeline.make F.P (F.o t) T R C t (F.stop t) (F.within _ h) h F.space

theorem measured (t : Tape α M D g.d) (h : Tape.WellFormed L t) :
    (F.line t).Measured s.δ s.g := (F.actual t h).metric

theorem scalar : Marked (fun t i => (F.chart t).scalar i-i) :=
  Sample.ticks_regular F.P T R C F.ha F.hm F.o F.residue

theorem endpoint : Arc (fun t i j => (F.line t).theta i≤j) := by
  apply (F.scalar.left.two (Arc.cap (s.g+s.δ+300*s.R))
    (fun a b => a+s.δ+300*s.R≤b)).iff
  intro t i j _ _
  have h : i≤(F.chart t).scalar i ∧ (F.chart t).scalar i<i+s.g :=
    F.P.range _ _ i
  change _ ↔ (F.chart t).scalar i+s.δ+300*s.R≤j
  omega

def cold : Progression (Tape.WellFormed L) F.line s.δ where
  toTiming := Timing.chart T R F.space F.ha F.hm F.hd C F.stop F.ruler F.limit
  delayed _ _ := rfl
  threshold := (Arc.literal (syntax_regular F.ha F.hm F.hd L)).two F.endpoint And
  post := by
    apply ((Probe.post T R F.space F.ha F.hm F.hd C F.stop F.ruler).two F.limit And).iff
    intro t i
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem index (k i : Nat) :
    Arc (fun t x z => Tape.WellFormed L t ∧
      ((F.line t).menu s.δ ((F.line t).pick (x+k)))[i]?=some z) := by
  apply (F.cold.menu s.δ k (i+1)).iff
  intro t x z _ _
  constructor
  · rintro ⟨h,v,e⟩
    have a := v.item (F.measured t h) ((search _ _ _).yes (Nat.lt_of_le_of_lt v.after v.live))
    unfold Line.pick at e
    rw [e,Nat.add_sub_cancel] at a
    exact ⟨h,a⟩

  · rintro ⟨h,a⟩
    have v := ((F.line t).in_menu _ _ _).mp (List.mem_of_getElem? a)
    exact ⟨h,Line.which (F.measured t h)
      ((search _ _ _).yes (Nat.lt_of_le_of_lt v.after v.live)) a⟩

end Almanac
end
end GSH.Mixed.Cold

