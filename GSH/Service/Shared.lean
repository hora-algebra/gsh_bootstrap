module

public import GSH.Service.Right

@[expose] public section

/-!
Appearance of earlier sites on two prefixes through the same
active output. The common segment can stop at the halt itself.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}
variable {I : Type} {num : Int}
    (reg : Pilot.Registry I num S.F.N) (step : Int)
    {d : Nat} {c j' : Nat} {l : S.tag} {o : V}

structure Together (F : Almanac T R s C L (Record D M V b Aux))
    (m : PortRef A M V D b Aux g.d) (t u : Incidence.Program A M V D b Aux g.d) : Prop where
  one : Tape.WellFormed L t
  two : Tape.WellFormed L u
  known : m.Known L t
  again : m.Known L u
  past : SamePast t u m.output
  left : m.haltAt s≤(F.line t).bound
  right : m.haltAt s≤(F.line u).bound

variable {F}
theorem deep_empty (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (l : m.haltAt s≤i) (r : i≤m.output) : ¬(F.line t).site i := by
  let W := F.actual t wf
  obtain ⟨u,f,v,w,st,en,h⟩ := Spot.installed (A:=W) yes
  have e : Geom.halt s u f=m.haltAt s := by
    rw [Geom.halt,PortRef.haltAt,st,←h];rfl
  exact w.void (by rw [e];exact l) (by have := w.slot_before;omega)

namespace Together
variable (k : F.Together m t t')
include k

theorem symm : F.Together m t' t :=
  ⟨k.two,k.one,k.again,k.known,k.past.symm,k.right,k.left⟩

theorem transport (hi : i≤m.output) (live : Alive (F.line t) i) : Alive (F.line t') i := by
  have e := Nat.lt_of_not_ge (fun l => deep_empty (F:=F) k.one k.known l hi live.2)
  have v := Nat.lt_of_lt_of_le e k.right
  have h : GSH.Sites.PastData (F.chart t) (F.chart t') i :=
    Timeline.site_history (A:=F.actual _ k.one) (B:=F.actual _ k.two)
      (P:=F.P) (o:=F.o t) (o':=F.o t') (k.past.shorter hi) live.1 v rfl rfl
  exact ⟨v,(h.same (Nat.le_refl _)).symm.trans live.2⟩

theorem same_west (limit : c≤m.output)
    (w : F.westAt S reg step t i c l) :
    F.westAt S reg step t' i c l := by
  obtain ⟨_,a,b,x,y,z⟩ := w
  obtain ⟨b',a'⟩ := k.transport (Nat.le_trans x limit) (i:=i) ⟨b,a⟩
  refine ⟨k.two,a',b',x,y,?_⟩
  intro j d h u r
  obtain ⟨b'',a''⟩ := k.symm.transport (Nat.le_trans h limit) ⟨u,r⟩
  exact z j d h b'' a''

theorem same_rate (l : i≤m.haltAt s) :
    between t i (m.haltAt s)=between t' i (m.haltAt s) :=
  same_interval (k.past.shorter (k.known.halt F.space).2) l

end Together
end Almanac
end
end GSH.Mixed.Cold
