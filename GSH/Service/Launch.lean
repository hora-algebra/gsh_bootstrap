module

public import GSH.Service.Displaced

@[expose] public section

/-!
The threshold of a single U. A real list begins strictly
after its closing symbol. Taking the maximum with the gap
one letter later removes any ambiguous uses on invalid data.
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

def uBit (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  ((F.uData S t i).map Prod.snd).getD false

def uSkip (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  max 1 (uDisplacement (L:=L) t i+extra s (F.uBit S t i)).toNat

def uFirst (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  (F.line t).pick (i+F.uSkip S t i)

def uReady (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :=
  Tape.WellFormed L t ∧ F.uData S t i≠none ∧ F.uFirst S t i<(F.line t).bound

theorem u_skip : Marked (F.uSkip S) :=
  F.closed_marked.two (F.u_marked S)
    (fun x y => max 1 (((x.map PortData.displacement).getD 0)+
      extra s ((y.map Prod.snd).getD false)).toNat)

theorem u_limit : Arc (fun t i j => i+F.uSkip S t i≤j) := by
  apply ((F.u_skip S).left.two (Arc.cap (3*g.d+s.δ+400*s.R+s.g+1)) (· ≤ ·)).iff
  intro t i j _ _
  have w := shift_bound (L:=L) t i
  unfold uSkip extra
  split <;> omega

theorem u_arc : Arc (fun t i j => F.uReady S t i ∧ F.uFirst S t i=j) := by
  have h := F.cold.pick (x:=fun t i => i+F.uSkip S t i) (fun _ _ => Nat.le_add_right ..)
    ((Arc.literal F.cold.regular).two (F.u_limit S) And)
  apply (h.two (F.u_marked S).left (fun k x => k ∧ x≠none)).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨wf,l,rfl⟩,d⟩; exact ⟨⟨wf,d,l⟩,rfl⟩
  · rintro ⟨⟨wf,d,l⟩,rfl⟩; exact ⟨⟨wf,l,rfl⟩,d⟩

theorem u_bound (h : F.uReady S t i) :
    i+F.uSkip S t i≤F.uFirst S t i ∧ F.uFirst S t i≤headAt t := by
  have u : min (i+F.uSkip S t i) (F.line t).bound≤F.uFirst S t i :=
    (GSH.Recall.search _ _ _).lower
  have := h.2.2
  exact ⟨by omega,F.inside h.1 h.2.2⟩

theorem u_strict (h : F.uReady S t i) : i<F.uFirst S t i := by
  have := (F.u_bound S h).1
  unfold uSkip at this
  omega

theorem u_site (h : F.uReady S t i) : (F.line t).site (F.uFirst S t i) :=
  (GSH.Recall.search _ _ _).yes h.2.2

theorem u_ok : Marked (F.uReady S) := by
  apply (F.u_arc S).after.iff
  intro t i _
  constructor
  · rintro ⟨_,_,_,h,_⟩;exact h
  · exact fun h => ⟨_,Nat.le_of_lt (F.u_strict S h),(F.u_bound S h).2,h,rfl⟩

end Almanac
end
end GSH.Mixed.Cold
