module

public import GSH.Mixed.VSource

@[expose] public section

/-!
Combination of the three fresh actions. A high on an actual
visit is distinct from every low opening. On the other gaps
the ownership test selects the pair only once, at its left.
-/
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

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}

structure Dispatching (F : Almanac T R s C L (Record D₀ M V b Aux)) where
  E : Type
  I : Type
  H : Type
  K : Dispatch.Service T p
  P : Pinning.Config E K.n K.τ
  S : Station K P
  B : Board K H (Record D₀ M V b Aux) g.d
  num : Int
  reg : Pilot.Registry I num S.F.N
  step : Int
  ready : West.Ready S s step
  prompt : F.Prompt S B
  minV : Nat

def selectLow (v : Option (PortRef.Pair α M V D₀ b Aux g.d))
    (left : Option (Ticket p M V)) (right : RightPacket p M V → Option (Ticket p M V)) :=
  v.bind fun x =>
    if x.2.kind.hard then none
    else if x.2.kind.right then right x.2.saved.right.packet
    else left

namespace Dispatching
variable (J : Dispatching F)

def low (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  selectLow (PortRef.folded L (erase w) i)
    (F.askU J.S J.reg J.step w i j)
    (F.askV J.S J.reg J.step J.minV w i j)

theorem low_arc : Arc J.low :=
  (F.opening.left.two (F.u_ask J.S J.reg J.step J.ready) selectLow).two
    (F.v_ask J.S J.reg J.step J.minV J.ready) (fun f r => f r)

theorem low_own (u : a.Own c L (erase w)) :
    J.low w a.output j=
      if c.kind.hard then none
      else if c.kind.right then
        F.askV J.S J.reg J.step J.minV w a.output j c.saved.right.packet
      else F.askU J.S J.reg J.step w a.output j := by
  rw [low,selectLow,u.folded F.opening_size]
  rfl

variable {J} {o o' : Ticket p M V}

theorem low_valid (h : J.low w i j=some o) :
    ∃ a c : PortRef α M V D₀ b Aux g.d, a.Own c L (erase w) ∧ a.output=i := by
  rw [low,selectLow] at h
  obtain ⟨⟨a,c⟩,m,_⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,c,u,l,_,_⟩ := PortRef.fold_ok m
  exact ⟨a,c,u,l⟩

theorem low_unique (h : J.low w i j=some o) (h' : J.low w i k=some o') : j=k := by
  obtain ⟨a,c,u,rfl⟩ := low_valid h
  rw [J.low_own u] at h h'
  split at h
  · contradiction
  next no =>
    rw [ite_eq_right no] at h'
    split at h
    · next yes => rw [ite_eq_left yes] at h';exact Almanac.v_unique u h h'
    next bad => rw [ite_eq_right bad] at h';exact Almanac.u_unique h h'

theorem low_stable (h : CommonSite F r w v q) (after : r≤i)
    (old : block (F.changed w) i+22≤block (F.changed w) q)
    (lo : i≤j) (le : j<q) (x : J.low w i j=some o) :
    J.low v i j=some o := by
  obtain ⟨a,c,u,rfl⟩ := low_valid x
  rw [J.low_own u] at x
  rw [J.low_own (h.owns u after old)]
  split at x
  · contradiction
  next no =>
    rw [ite_eq_right no]
    split at x
    · next yes =>
      rw [ite_eq_left yes]
      exact Almanac.v_transfer J.ready h u after old lo (Nat.le_of_lt le) x
    next bad =>
      rw [ite_eq_right bad]
      exact Almanac.u_transfer J.ready h u.start.1 (Nat.le_of_lt le) x

variable (J)

def all (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  if Almanac.permitted L w ∧ Attend (F.changed w) i then
    F.askHigh J.S J.B w i j
  else J.low w i j

theorem all_arc : Arc J.all := by
  apply (F.recorded.attended.left.two ((F.h_ask J.S J.B).two J.low_arc Prod.mk)
    (fun k z => if k then z.1 else z.2)).congr
  intro w i j _ _
  unfold all;split <;> rfl

theorem high_visit (ok : Almanac.permitted L w) (e : Attend (F.changed w) i) :
    J.all w i j=F.askHigh J.S J.B w i j := by rw [all,ite_eq_left ⟨ok,e⟩]

theorem low_visit (u : a.Known L (erase w)) :
    J.all w a.output j=J.low w a.output j := by
  rw [all,ite_eq_right]
  intro e
  exact u.void (F:=F) e.1 (Nat.sub_le _ _) (Nat.le_refl _) e.2.alive.2

def source (early : 22≤m) : Source F p m where
  ask := J.all
  finite := J.all_arc
  unique := by
    intro w i j k o u x y
    unfold all at x y
    split at x
    · next h =>
      rw [ite_eq_left h] at y
      exact (Almanac.h_valid.mp x).2.1.symm.trans (Almanac.h_valid.mp y).2.1
    next h => rw [ite_eq_right h] at y;exact low_unique x y
  stable := by
    intro r w v q i j o h after old lo le x
    by_cases att : Attend (F.changed w) i
    · rw [J.high_visit h.first att] at x
      rw [J.high_visit h.second ((h.same_visit (by omega)).mp att)]
      exact (Almanac.highSource J.prompt (m:=m) (by omega)).stable h after old lo le x
    simp only [all,att,←h.same_visit (show i≤q by omega),and_false,ite_false] at x ⊢
    exact low_stable h after (by omega) lo le x

end Dispatching
end
end GSH.Mixed.Cold
