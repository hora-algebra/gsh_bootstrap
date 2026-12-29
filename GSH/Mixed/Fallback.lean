module

public import GSH.Mixed.Combined

@[expose] public section

/-!
Final debit and the hard payment. In an unlike pair the
full product from the original debit is used even when the
first notice has since been dismissed. A successful incoming
terminal replaces, not augments, this fallback.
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

namespace PortRef

theorem Owned.start_equal (h : Owned L t i j) (large : 3*g.d<L) (l : Owned L t k j) :
    i=k := by
  obtain ⟨a,c,u,rfl,rfl⟩ := h.spots
  obtain ⟨z,v,s,rfl,h⟩ := l.spots
  have e := s.end_known.same u.end_known (by omega) h
  rw [e] at s
  rw [u.unique_left large s]

theorem Known.last_owner (h : c.Known L t) (l : c.output=headAt t) (pos : 0<L) :
    ∃a : PortRef α M V D₀ b Aux g.d, a.Own c L t := by
  rcases covered h with ⟨k,own⟩|⟨a,u,_⟩
  · rcases own with ⟨x,rfl⟩|m
    · exact ⟨_,Or.inl ⟨x,rfl⟩⟩
    have := m.order pos
    have := m.2.1.long
    omega
  exact ⟨a,u⟩

def gain (T : Action α M V) (c : PortRef α M V D₀ b Aux g.d) : V :=
  if c.kind.right then c.saved.right.now else T.zero

end PortRef

namespace Dispatching
variable (J : Dispatching F)

def closing (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  Earlier.value (fun t i j (_ : Unit) => PortRef.Owned L t i j)
    (fun t i j _ => T.act (F.debit J.S J.reg J.step t i) (prod T (between t i j))) t j

include F in
theorem lone :
    Earlier.Unique (fun (t : Incidence.Program α M V D₀ b Aux g.d) i j (_ : Unit) =>
      PortRef.Owned L t i j) :=
  fun _ _ x y => ⟨x.start_equal F.opening_size y,rfl⟩

theorem closing_marked : Marked J.closing :=
  Earlier.marked ((PortRef.owned F.ha F.hm F.hd F.length_pos).map (fun h (_ : Unit) => h))
    ((F.debit_marked J.S J.reg J.step J.ready).left.two (Arc.product T F.hm)
      (fun x g _ => T.act x g)) (lone (F:=F))

theorem closing_exact (u : a.Own c L t) :
    J.closing t c.output=some (T.act (F.debit J.S J.reg J.step t a.output)
      (prod T (between t a.output c.output))) :=
  Earlier.known (lone (F:=F))
    (fun t i j _ => T.act (F.debit J.S J.reg J.step t i) (prod T (between t i j)))
    (a:=()) u.order u.owned

def adjustment (x : Option V) (u : Option (PortRef α M V D₀ b Aux g.d)) :=
  match x,u with
  | some v,some z => J.K.B.correct v (z.gain T)
  | _,_ => T.zero

def fallback (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  J.adjustment (J.closing t j) (PortRef.normalized L t j)

theorem fallback_marked : Marked J.fallback :=
  J.closing_marked.two (PortRef.finite F.ha F.hm F.hd F.length_pos) J.adjustment

theorem fallback_exact (u : a.Own c L t) :
    J.fallback t c.output=J.K.B.correct
      (T.act (F.debit J.S J.reg J.step t a.output)
        (prod T (between t a.output c.output))) (c.gain T) := by
  rw [fallback,J.closing_exact u,u.end_known.norm F.length_pos]
  rfl

def balance (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) :=
  if Through t then J.fallback (erase (attach w t)) (headAt (attach w t)) else T.zero

theorem balance_read (w : Journal α M (Record D₀ M V b Aux) g.d) : Observable (J.balance w) := by
  have k : Observable (fun x => J.fallback (erase (attach w x)) (headAt (attach w x))) := by
    obtain ⟨C,h⟩ := J.fallback_marked.erase.onSuffix w
    refine ⟨C,?_⟩
    intro x y e
    simpa only [List.append_nil,Journal.length_at,Journal.point,gap.at_last] using h e (rfl : C.read []=C.read [])
  exact through_test.two k (fun e x => if e then x else T.zero)

theorem balance_exact (z : Through t) (u : a.Own c L (erase (attach w t)))
    (l : c.output=headAt (attach w t)) :
    J.balance w t=J.K.B.correct
      (T.act (F.debit J.S J.reg J.step (erase (attach w t)) a.output)
        (prod T (between (erase (attach w t)) a.output c.output))) (c.gain T) := by
  rw [balance,ite_eq_left z,←l]
  exact J.fallback_exact u

end Dispatching
end
end GSH.Mixed.Cold
