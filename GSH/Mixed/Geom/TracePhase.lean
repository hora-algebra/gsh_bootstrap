module

public import GSH.Mixed.Geom.Confined

@[expose] public section

/-! The phased word and both nominal endpoints of an actual
shortened group relative to a representative gap. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c : Nat} {B : Group α} {q : List (Group α)} {P : Pins K}

def atGap (F : Run α) (a c : Nat) := shift F.f ((a:Int)-c)

theorem atGap.unique (F : Run α) (a c : Nat) {G : Run α}
    (e : atGap F a c=atGap G a c) : F.f=G.f := by
  funext i
  have h := congrFun e (i-((a:Int)-c))
  unfold atGap shift at h
  rwa [show (a:Int)-c+(i-((a:Int)-c))=i by omega] at h

theorem Run.Yes.touch {G : Run α} {L' : Nat}
    (yes : F.Yes R w L) (ok : G.Yes R w L') (sf : 0<L) (sg : 0<L')
    (agree : F.f=G.f) (lo : F.lo≤a) (hi : a≤F.hi)
    (lo' : G.lo≤a) (hi' : a≤G.hi) : F=G := by
  have := yes.extent sf
  have := ok.extent sg
  apply yes.same ok agree
  by_cases left : F.hi=G.lo
  · have late : F.hi<w.length := by have := ok.support.right;omega
    exact (yes.support.ends late (by
      rw [agree]
      exact ok.support.letters _ (by omega) (by omega))).elim
  by_cases right : G.hi=F.lo
  · have late : G.hi<w.length := by have := yes.support.right;omega
    exact (ok.support.ends late (by
      rw [←agree]
      exact yes.support.letters _ (by omega) (by omega))).elim
  omega

namespace Group

theorem phase_step (h : B.Good K w) (c : Nat) :
    atGap B.run (B.first R) c=atGap B.run (B.last R) c := by
  funext i
  have e := h.1.support.primitive.2.1.natural ((B.first R:Int)-c+i) (B.z*g.period)
  rw [atGap,atGap,shift,shift,Good.length B R,Int.natCast_add,Int.natCast_mul]
  rw [show (B.first R:Int)+((B.z*g.period:Nat):Int)*B.run.q-c+i=
    (B.first R:Int)-c+i+((B.z*g.period:Nat):Int)*B.run.q by omega]
  exact e.symm

namespace Trace
variable (h : Trace K w B U.prior c U.start) (e : U.run=B.run)
include h e

theorem erased : U.erased=B.z*g.period := by
  rw [Panel.erased,e]
  exact h.valid.delete h.small h.entry

theorem bounds :
    U.start≤c ∧ c≤U.start+B.x*B.run.q ∧
    U.nominalStart+(B.x:Int)*B.run.q=c ∧ U.nominalStop=c+B.y*B.run.q := by
  have place := h.place
  have begin := (h.valid.ports h.small h.entry).1
  have first := Good.left_length B R
  have last := h.valid.right_length
  have span := Good.length B R
  rw [←e] at place begin first last span
  change (U.start:Int)+B.first R=c+U.first at place
  change U.first≤B.first R at begin
  have adv := U.advance
  rw [h.erased e] at adv
  have := U.enter
  have := U.leave
  have := U.relation
  rw [←e]
  unfold Panel.nominalStart Panel.nominalStop
  omega

theorem phase :
    U.phase=atGap B.run (B.first R) c := by
  have place := h.place
  rw [←e] at place
  change (U.start:Int)+B.first R=c+U.first at place
  rw [←e]
  have raw := U.restore (f:=U.phase) rfl
  funext i
  unfold atGap shift
  rw [←raw]
  unfold shift
  congr 1
  omega

end Trace
end Group
end
end GSH.Mixed.Geom
