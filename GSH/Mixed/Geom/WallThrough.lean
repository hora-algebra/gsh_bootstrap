module

public import GSH.Mixed.Geom.ThroughPoint
public import GSH.Mixed.Geom.EastView
public import GSH.Mixed.Geom.WallClock
public import GSH.Mixed.Geom.WallPower

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Mixed GSH.Mixed.Cold GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}



namespace Inward
variable (h : Inward F t u i k)
include h

theorem reverse (old : WellFormed L t) (new : WellFormed L u) :
    Inward F u t i k := by
  obtain ⟨x,past,pos,a,b,c,d,cost⟩ := h
  have cmp := Timeline.exposed (A:=F.actual t old) (B:=F.actual u new)
    (P:=F.P) (o:=F.o t) (o':=F.o u) past a b rfl rfl c
  change (F.line t).Exposed (F.line u) x at cmp
  refine ⟨x,past.symm,pos,b,a,d,c,?_⟩
  rw [←cmp.clock c (Nat.le_of_lt pos),←cmp.clock c (Nat.le_refl _)]
  exact cost

theorem bridge (old : WellFormed L t) (new : WellFormed L u)
    (limit : (F.line u).clock s.δ q+100*s.δ≤(F.line t).clock s.δ i+k*s.δ) :
    Follow.ThroughPoint F t u q := by
  obtain ⟨x,past,_,a,b,c,_,cost⟩ := h
  have cmp : (F.line t).Exposed (F.line u) x :=
    Timeline.exposed (A:=F.actual t old) (B:=F.actual u new)
      (P:=F.P) (o:=F.o t) (o':=F.o u) past a b rfl rfl c
  have late : q<x := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (F.line u).ordered s.δ bad
    rw [←cmp.clock c (Nat.le_refl _)] at this
    omega
  refine ⟨old,new,x,past,cmp,c,?_⟩
  rw [cmp.clock c (Nat.le_of_lt late)]
  omega

theorem base (old : WellFormed L t) (new : WellFormed L u) :
    (F.line t).clock s.δ i=(F.line u).clock s.δ i := by
  obtain ⟨x,past,pos,a,b,c,_⟩ := h
  have cmp : (F.line t).Exposed (F.line u) x :=
    Timeline.exposed (A:=F.actual t old) (B:=F.actual u new)
      (P:=F.P) (o:=F.o t) (o':=F.o u) past a b rfl rfl c
  exact cmp.clock c (Nat.le_of_lt pos)

end Inward
end
end GSH.Mixed.Geom
