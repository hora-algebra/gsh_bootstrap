module

public import GSH.Mixed.Geom.RoleOwner

@[expose] public section

/-! A short right-only lookup cannot see through the common
suffix boundary. A large directed distance from the recovered
source forces a gap without sites and hence costs at most 42. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

namespace Late
variable (h : Late F t u x y)
include h


theorem brief_bound {c : Nat} {tag : S.tag}
    (name : West.Names S reg step s (F.line t) c i tag) (prior : a.input≤c+3*g.d)
    (far : (F.line t).clock s.δ x+200*s.δ≤(F.line t).clock s.δ a.input) :
    x+2*s.δ≤i := by
  have price : (F.line t).clock s.δ c≤(F.line t).clock s.δ (i+2*s.δ)+40*s.δ :=
    no_sites _ (fun _ l r => name.2.2.2.2 _ l (Nat.le_of_lt r))
  have up := (F.line t).ordered s.δ prior
  have gap := (F.line t).at_most s.δ (Nat.le_add_right c (3*g.d))
  have once := (F.line t).at_most s.δ (Nat.le_add_right i (2*s.δ))
  have := h.left
  have := F.space.facts
  have := F.space.large
  apply Nat.le_of_not_gt
  intro early
  have before := (F.line t).ordered s.δ (Nat.le_of_lt early)
  have z := (F.line t).at_most s.δ (Nat.le_add_right x (2*s.δ))
  omega

theorem names {c c' : Nat} {tag : S.tag}
    (name : West.Names S reg step s (F.line t) c i tag)
    (eq : i+y=i'+x) (eq' : c+y=c'+x) (low : x+2*s.δ≤i) :
    West.Names S reg step s (F.line u) c' i' tag := by
  have inside : i<F.stop t := name.2.1
  have := name.2.2.1
  refine ⟨(h.site eq low).symm.trans name.1,(h.live eq).mp inside,by omega,
    by rw [show c'-i'=c-i by omega];exact name.2.2.2.1,?_⟩
  intro z after before live yes
  let q := x+(z-y)
  have same : q+y=z+x := by unfold q;omega
  have valid := (h.live same).mpr live
  exact name.2.2.2.2 q (by omega) (by omega) valid ((h.site same (by omega)).trans yes)

theorem short {v : V} {m : Gap b} (ready : West.Ready S s step)
    (far : (F.line t).clock s.δ x+200*s.δ≤(F.line t).clock s.δ a.input)
    (e : a.Shift a' x y)
    (yes : F.shortAt S reg step (m.span.val-100*(s.δ:Int)) t (a.haltAt s)=some v) :
    F.shortAt S reg step (m.span.val-100*(s.δ:Int)) u (a'.haltAt s)=some v := by
  obtain ⟨i,l,le,⟨c,offset,lt,hi,_,name⟩,val⟩ := Earlier.used yes
  have tr : a.input≤c+3*g.d := by
    have z := a.halt_eq F.space
    unfold PortRef.left at z
    omega
  have ahead := h.brief_bound (a:=a) name tr far
  let i' := y+(i-x)
  let c' := y+(c-x)
  have eq : i+y=i'+x := by unfold i';omega
  have eq' : c+y=c'+x := by unfold c';omega
  have adj := e.halt F.space
  rw [F.short_true S reg step ready h.new (h.names name eq eq' ahead)
    (by omega) (by omega) (by have := h.size;omega),
    ←h.segment eq adj (by have := F.space.facts;omega) (by have := F.space.facts;omega)]
  exact congrArg some val

end Late
end
end GSH.Mixed.Cold
